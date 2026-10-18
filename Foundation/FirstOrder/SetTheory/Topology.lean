module

public import Foundation.FirstOrder.SetTheory.Real

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

namespace Topology

/-- A set-theoretic topological space is encoded as the pair `(space, topology)`. -/
noncomputable def mk (X τ : V) : V := ⟨X, τ⟩ₖ

/-- The underlying space of a set-theoretic topological space. -/
noncomputable def space (T : V) : V := kpair.π₁ T

/-- The topology of a set-theoretic topological space. -/
noncomputable def topology (T : V) : V := kpair.π₂ T

instance mk.definable : ℒₛₑₜ-function₂[V] mk := by
  simpa [mk] using (show ℒₛₑₜ-function₂[V] kpair from inferInstance)

instance space.definable : ℒₛₑₜ-function₁[V] space := by
  simpa [space] using (show ℒₛₑₜ-function₁[V] kpair.π₁ from inferInstance)

instance topology.definable : ℒₛₑₜ-function₁[V] topology := by
  simpa [topology] using (show ℒₛₑₜ-function₁[V] kpair.π₂ from inferInstance)

@[simp] lemma space_mk (X τ : V) : space (mk X τ) = X := by
  simp [mk, space]

@[simp] lemma topology_mk (X τ : V) : topology (mk X τ) = τ := by
  simp [mk, topology]

end Topology

/-- A topology on `X` is a collection of subsets of `X` containing `∅` and `X`,
closed under arbitrary unions and binary intersections. -/
def IsTopologyOn (τ X : V) : Prop :=
  τ ⊆ ℘ X ∧
  (∅ : V) ∈ τ ∧
  X ∈ τ ∧
  (∀ 𝒰 : V, 𝒰 ∈ ℘ τ → ⋃ˢ 𝒰 ∈ τ) ∧
  ∀ U : V, U ∈ τ → ∀ W : V, W ∈ τ → U ∩ W ∈ τ

instance IsTopologyOn.definable : ℒₛₑₜ-relation[V] IsTopologyOn := by
  change ℒₛₑₜ-relation[V] (fun τ X ↦
    τ ⊆ ℘ X ∧
    (∅ : V) ∈ τ ∧
    X ∈ τ ∧
    (∀ 𝒰 : V, 𝒰 ∈ ℘ τ → ⋃ˢ 𝒰 ∈ τ) ∧
    ∀ U : V, U ∈ τ → ∀ W : V, W ∈ τ → U ∩ W ∈ τ)
  definability

namespace IsTopologyOn

lemma subset_power {τ X : V} (h : IsTopologyOn τ X) : τ ⊆ ℘ X := h.1

lemma empty_mem {τ X : V} (h : IsTopologyOn τ X) : (∅ : V) ∈ τ := h.2.1

lemma space_mem {τ X : V} (h : IsTopologyOn τ X) : X ∈ τ := h.2.2.1

lemma sUnion_mem {τ X 𝒰 : V} (h : IsTopologyOn τ X) (h𝒰 : 𝒰 ⊆ τ) :
    ⋃ˢ 𝒰 ∈ τ := by
  exact h.2.2.2.1 𝒰 (by simpa [mem_power_iff] using h𝒰)

lemma inter_mem {τ X U W : V} (h : IsTopologyOn τ X) (hU : U ∈ τ) (hW : W ∈ τ) :
    U ∩ W ∈ τ :=
  h.2.2.2.2 U hU W hW

lemma member_subset_space {τ X U : V} (h : IsTopologyOn τ X) (hU : U ∈ τ) :
    U ⊆ X := by
  exact mem_power_iff.mp (h.subset_power U hU)

end IsTopologyOn

/-- A set-theoretic topological space is a pair `(space, topology on space)`. -/
def IsTopologicalSpace (T : V) : Prop :=
  IsTopologyOn (Topology.topology T) (Topology.space T)

instance IsTopologicalSpace.definable : ℒₛₑₜ-predicate[V] IsTopologicalSpace := by
  change ℒₛₑₜ-predicate[V] (fun T ↦ IsTopologyOn (Topology.topology T) (Topology.space T))
  definability

namespace IsTopologicalSpace

lemma isTopologyOn {T : V} (h : IsTopologicalSpace T) :
    IsTopologyOn (Topology.topology T) (Topology.space T) := h

lemma empty_mem_topology {T : V} (h : IsTopologicalSpace T) :
    (∅ : V) ∈ Topology.topology T :=
  h.empty_mem

lemma space_mem_topology {T : V} (h : IsTopologicalSpace T) :
    Topology.space T ∈ Topology.topology T :=
  h.space_mem

end IsTopologicalSpace

/-- A topological space is Hausdorff when any two distinct points can be separated
by disjoint open sets. -/
def IsHausdorff (T : V) : Prop :=
  ∀ x : V, x ∈ Topology.space T →
  ∀ y : V, y ∈ Topology.space T →
    x ≠ y →
      ∃ U : V, U ∈ Topology.topology T ∧ x ∈ U ∧
        ∃ W : V, W ∈ Topology.topology T ∧ y ∈ W ∧ U ∩ W = ∅

instance IsHausdorff.definable : ℒₛₑₜ-predicate[V] IsHausdorff := by
  change ℒₛₑₜ-predicate[V] (fun T ↦
    ∀ x : V, x ∈ Topology.space T →
    ∀ y : V, y ∈ Topology.space T →
      x ≠ y →
        ∃ U : V, U ∈ Topology.topology T ∧ x ∈ U ∧
          ∃ W : V, W ∈ Topology.topology T ∧ y ∈ W ∧ U ∩ W = ∅)
  definability

namespace IsHausdorff

lemma exists_disjoint_open {T x y : V} (h : IsHausdorff T)
    (hx : x ∈ Topology.space T) (hy : y ∈ Topology.space T) (hxy : x ≠ y) :
    ∃ U : V, U ∈ Topology.topology T ∧ x ∈ U ∧
      ∃ W : V, W ∈ Topology.topology T ∧ y ∈ W ∧ U ∩ W = ∅ :=
  h x hx y hy hxy

end IsHausdorff

/-- A subset of a topological space is closed when its relative complement is open. -/
def IsClosed (T A : V) : Prop :=
  A ⊆ Topology.space T ∧ Topology.space T \ A ∈ Topology.topology T

instance IsClosed.definable : ℒₛₑₜ-relation[V] IsClosed := by
  change ℒₛₑₜ-relation[V] (fun T A ↦
    A ⊆ Topology.space T ∧ Topology.space T \ A ∈ Topology.topology T)
  definability

namespace IsClosed

lemma subset_space {T A : V} (h : IsClosed T A) :
    A ⊆ Topology.space T := h.1

lemma complement_mem {T A : V} (h : IsClosed T A) :
    Topology.space T \ A ∈ Topology.topology T := h.2

end IsClosed

/-- A neighborhood of `x` in `T` is a subset of the space containing an open set
that contains `x`. -/
def IsNeighborhood (T x U : V) : Prop :=
  U ⊆ Topology.space T ∧
  ∃ V : V, V ∈ Topology.topology T ∧ x ∈ V ∧ V ⊆ U

instance IsNeighborhood.definable : ℒₛₑₜ-relation₃[V] IsNeighborhood := by
  change ℒₛₑₜ-relation₃[V] (fun T x U ↦
    U ⊆ Topology.space T ∧
    ∃ V : V, V ∈ Topology.topology T ∧ x ∈ V ∧ V ⊆ U)
  definability

namespace IsNeighborhood

lemma subset_space {T x U : V} (h : IsNeighborhood T x U) :
    U ⊆ Topology.space T := h.1

lemma mem {T x U : V} (h : IsNeighborhood T x U) :
    x ∈ U := by
  rcases h.2 with ⟨V, -, hxV, hVU⟩
  exact hVU x hxV

lemma of_open {T x U : V} (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology T) (hx : x ∈ U) :
    IsNeighborhood T x U := by
  refine ⟨hT.isTopologyOn.member_subset_space hU, ⟨U, hU, hx, ?_⟩⟩
  intro z hz
  exact hz

end IsNeighborhood

/-- A sequence in a topological space is a function from `ω` into the underlying
space. -/
def IsSequenceIn (T s : V) : Prop :=
  s ∈ Topology.space T ^ (ω : V)

instance IsSequenceIn.definable : ℒₛₑₜ-relation[V] IsSequenceIn := by
  change ℒₛₑₜ-relation[V] (fun T s ↦ s ∈ Topology.space T ^ (ω : V))
  definability

namespace IsSequenceIn

lemma mem_function {T s : V} (h : IsSequenceIn T s) :
    s ∈ Topology.space T ^ (ω : V) := h

lemma value_mem_space {T s n : V} (h : IsSequenceIn T s) (hn : n ∈ (ω : V)) :
    s ‘ n ∈ Topology.space T := by
  exact range_subset_of_mem_function h.mem_function _
    (SetTheory.value_mem_range h.mem_function hn)

end IsSequenceIn

/-- The coordinate sequence `n ↦ (s n) i` of an `ω`-sequence of functions. -/
noncomputable def coordinateSequence [V ⊧ₘ* 𝗭𝗙] (s i : V) : V := by
  classical
  let F : V → V := fun n ↦ (s ‘ n) ‘ i
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun n ↦ (s ‘ n) ‘ i)
    definability
  exact Classical.choose <|
    replacement_graph_exists_on_of_definableFunction
      (X := (ω : V)) (F := F) hFdef

lemma coordinateSequence_spec [V ⊧ₘ* 𝗭𝗙] (s i : V) :
    IsFunction (coordinateSequence s i) ∧
      domain (coordinateSequence s i) = (ω : V) ∧
      ∀ n ∈ (ω : V), ∀ y,
        ⟨n, y⟩ₖ ∈ coordinateSequence s i ↔ y = (s ‘ n) ‘ i := by
  classical
  let F : V → V := fun n ↦ (s ‘ n) ‘ i
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun n ↦ (s ‘ n) ‘ i)
    definability
  simpa [coordinateSequence, F] using
    (Classical.choose_spec <|
      replacement_graph_exists_on_of_definableFunction
        (X := (ω : V)) (F := F) hFdef)

lemma coordinateSequence_value [V ⊧ₘ* 𝗭𝗙] (s i n : V) (hn : n ∈ (ω : V)) :
    (coordinateSequence s i) ‘ n = (s ‘ n) ‘ i := by
  have hspec := coordinateSequence_spec (V := V) s i
  letI : IsFunction (coordinateSequence s i) := hspec.1
  have hdom : n ∈ domain (coordinateSequence s i) := by
    simpa [hspec.2.1] using hn
  exact (IsFunction.value_eq_iff_kpair_mem
    (f := coordinateSequence s i) (x := n)
    (y := (s ‘ n) ‘ i) hdom).2
      ((hspec.2.2 n hn ((s ‘ n) ‘ i)).2 rfl)

lemma coordinateSequence_eq_iff [V ⊧ₘ* 𝗭𝗙] {c s i : V} :
    c = coordinateSequence s i ↔
      IsFunction c ∧ domain c = (ω : V) ∧
        ∀ n ∈ (ω : V), ∀ y,
          ⟨n, y⟩ₖ ∈ c ↔ y = (s ‘ n) ‘ i := by
  constructor
  · intro h
    subst h
    exact coordinateSequence_spec (V := V) s i
  · intro hc
    have hspec := coordinateSequence_spec (V := V) s i
    ext p
    constructor
    · intro hp
      letI : IsFunction c := hc.1
      have hfun : c ∈ range c ^ domain c := IsFunction.mem_function c
      have hpProd := subset_prod_of_mem_function hfun p hp
      rcases mem_prod_iff.mp hpProd with ⟨n, hnDom, y, _hyRange, hpEq⟩
      subst hpEq
      have hnω : n ∈ (ω : V) := by
        simpa [hc.2.1] using hnDom
      have hyEq : y = (s ‘ n) ‘ i := (hc.2.2 n hnω y).1 hp
      exact (hspec.2.2 n hnω y).2 hyEq
    · intro hp
      letI : IsFunction (coordinateSequence s i) := hspec.1
      have hfun : coordinateSequence s i ∈
          range (coordinateSequence s i) ^ domain (coordinateSequence s i) :=
        IsFunction.mem_function (coordinateSequence s i)
      have hpProd := subset_prod_of_mem_function hfun p hp
      rcases mem_prod_iff.mp hpProd with ⟨n, hnDom, y, _hyRange, hpEq⟩
      subst hpEq
      have hnω : n ∈ (ω : V) := by
        simpa [hspec.2.1] using hnDom
      have hyEq : y = (s ‘ n) ‘ i := (hspec.2.2 n hnω y).1 hp
      exact (hc.2.2 n hnω y).2 hyEq

instance coordinateSequence.definable [V ⊧ₘ* 𝗭𝗙] :
    ℒₛₑₜ-function₂[V] coordinateSequence := by
  let R : V → V → V → Prop := fun c s i ↦
    IsFunction c ∧ domain c = (ω : V) ∧
      ∀ n ∈ (ω : V), ∀ y,
        ⟨n, y⟩ₖ ∈ c ↔ y = (s ‘ n) ‘ i
  have hR : ℒₛₑₜ-relation₃[V] R := by
    dsimp [R]
    definability
  have hEq : (fun c s i : V ↦ c = coordinateSequence s i) = R := by
    funext c s i
    exact propext (coordinateSequence_eq_iff (V := V) (c := c) (s := s) (i := i))
  show ℒₛₑₜ-relation₃[V] (fun c s i : V ↦ c = coordinateSequence s i)
  exact hEq ▸ hR

lemma coordinateSequence_mem_function [V ⊧ₘ* 𝗭𝗙] {s i Y : V}
    (hY : ∀ n : V, n ∈ (ω : V) → (s ‘ n) ‘ i ∈ Y) :
    coordinateSequence s i ∈ Y ^ (ω : V) := by
  have hspec := coordinateSequence_spec (V := V) s i
  letI : IsFunction (coordinateSequence s i) := hspec.1
  refine mem_function.intro ?_ ?_
  · intro p hp
    have hfun : coordinateSequence s i ∈
        range (coordinateSequence s i) ^ domain (coordinateSequence s i) :=
      IsFunction.mem_function (coordinateSequence s i)
    have hpProd := subset_prod_of_mem_function hfun p hp
    rcases mem_prod_iff.mp hpProd with ⟨n, hnDom, y, _hyRange, hpEq⟩
    subst hpEq
    have hnω : n ∈ (ω : V) := by
      simpa [hspec.2.1] using hnDom
    have hyEq : y = (s ‘ n) ‘ i := (hspec.2.2 n hnω y).1 hp
    exact mem_prod_iff.mpr ⟨n, hnω, y, by simpa [hyEq] using hY n hnω, rfl⟩
  · intro n hnω
    refine ExistsUnique.intro ((s ‘ n) ‘ i)
      ((hspec.2.2 n hnω ((s ‘ n) ‘ i)).2 rfl) ?_
    intro y hy
    exact (hspec.2.2 n hnω y).1 hy

/-- A sequence `s : ω → T` converges to `x` when every open set containing `x`
eventually contains all sequence values. -/
def IsSequenceLimit (T s x : V) : Prop :=
  IsSequenceIn T s ∧
  x ∈ Topology.space T ∧
  ∀ U : V, U ∈ Topology.topology T → x ∈ U →
    ∃ N : V, N ∈ (ω : V) ∧
      ∀ n : V, n ∈ (ω : V) → N ⊆ n → s ‘ n ∈ U

instance IsSequenceLimit.definable : ℒₛₑₜ-relation₃[V] IsSequenceLimit := by
  letI : ℒₛₑₜ-function₂[V] value := value.definable
  change ℒₛₑₜ-relation₃[V] (fun T s x ↦
    IsSequenceIn T s ∧
    x ∈ Topology.space T ∧
    ∀ U : V, U ∈ Topology.topology T → x ∈ U →
      ∃ N : V, N ∈ (ω : V) ∧
        ∀ n : V, n ∈ (ω : V) → N ⊆ n → s ‘ n ∈ U)
  definability

namespace IsSequenceLimit

lemma sequence {T s x : V} (h : IsSequenceLimit T s x) :
    IsSequenceIn T s := h.1

lemma point_mem_space {T s x : V} (h : IsSequenceLimit T s x) :
    x ∈ Topology.space T := h.2.1

lemma eventually_mem_open {T s x U : V} (h : IsSequenceLimit T s x)
    (hU : U ∈ Topology.topology T) (hxU : x ∈ U) :
    ∃ N : V, N ∈ (ω : V) ∧
      ∀ n : V, n ∈ (ω : V) → N ⊆ n → s ‘ n ∈ U :=
  h.2.2 U hU hxU

lemma value_mem_space {T s x n : V} (h : IsSequenceLimit T s x)
    (hn : n ∈ (ω : V)) :
    s ‘ n ∈ Topology.space T :=
  h.sequence.value_mem_space hn

end IsSequenceLimit

/-- A sequence has a limit in `T` when it converges to some point of `T`. -/
def HasSequenceLimit (T s : V) : Prop :=
  ∃ x : V, IsSequenceLimit T s x

instance HasSequenceLimit.definable : ℒₛₑₜ-relation[V] HasSequenceLimit := by
  change ℒₛₑₜ-relation[V] (fun T s ↦ ∃ x : V, IsSequenceLimit T s x)
  definability

lemma isSequenceLimit_unique_of_isHausdorff {T s x y : V}
    (hT : IsHausdorff T) (hx : IsSequenceLimit T s x) (hy : IsSequenceLimit T s y) :
    x = y := by
  by_contra hxy
  rcases hT.exists_disjoint_open hx.point_mem_space hy.point_mem_space hxy with
    ⟨U, hUopen, hxU, W, hWopen, hyW, hUW⟩
  rcases hx.eventually_mem_open hUopen hxU with ⟨N, hNω, hNU⟩
  rcases hy.eventually_mem_open hWopen hyW with ⟨M, hMω, hMW⟩
  letI : IsOrdinal N := IsOrdinal.nat hNω
  letI : IsOrdinal M := IsOrdinal.nat hMω
  rcases IsOrdinal.subset_or_supset (α := N) (β := M) with hNM | hMN
  · have hMsub : M ⊆ M := fun z hz ↦ hz
    have hsM : s ‘ M ∈ U ∩ W := by
      exact mem_inter_iff.mpr ⟨hNU M hMω hNM, hMW M hMω hMsub⟩
    rw [hUW] at hsM
    exact not_mem_empty hsM
  · have hNsub : N ⊆ N := fun z hz ↦ hz
    have hsN : s ‘ N ∈ U ∩ W := by
      exact mem_inter_iff.mpr ⟨hNU N hNω hNsub, hMW N hNω hMN⟩
    rw [hUW] at hsN
    exact not_mem_empty hsN

namespace IsHausdorff

lemma sequenceLimit_unique {T s x y : V} (hT : IsHausdorff T)
    (hx : IsSequenceLimit T s x) (hy : IsSequenceLimit T s y) :
    x = y :=
  isSequenceLimit_unique_of_isHausdorff hT hx hy

end IsHausdorff

def sequenceLimitPairProperty (p : V) : Prop :=
  IsHausdorff (kpair.π₁ p) ∧ HasSequenceLimit (kpair.π₁ p) (kpair.π₂ p)

lemma sequenceLimitPair_existsUnique (p : V)
    (hp : sequenceLimitPairProperty p) :
    ∃! x : V, IsSequenceLimit (kpair.π₁ p) (kpair.π₂ p) x := by
  rcases hp with ⟨hHaus, x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact isSequenceLimit_unique_of_isHausdorff hHaus hy hx

/-- The limit value of a sequence in a Hausdorff space, returning `∅` when the
space is not Hausdorff or the sequence has no limit. -/
noncomputable def sequenceLimit (T s : V) : V :=
  Classical.extendedChoose! sequenceLimitPair_existsUnique (∅ : V) ⟨T, s⟩ₖ

lemma sequenceLimit_spec {T s : V} (hT : IsHausdorff T)
    (hs : HasSequenceLimit T s) :
    IsSequenceLimit T s (sequenceLimit T s) := by
  have hp : sequenceLimitPairProperty (⟨T, s⟩ₖ : V) := by
    simpa [sequenceLimitPairProperty] using And.intro hT hs
  simpa [sequenceLimit, sequenceLimitPairProperty] using
    (Classical.extendedchoose!_spec
      (h := sequenceLimitPair_existsUnique) (default := (∅ : V))
      (x := (⟨T, s⟩ₖ : V)) hp)

lemma sequenceLimit_eq_of_isSequenceLimit {T s x : V}
    (hT : IsHausdorff T) (hx : IsSequenceLimit T s x) :
    sequenceLimit T s = x := by
  exact isSequenceLimit_unique_of_isHausdorff hT
    (sequenceLimit_spec hT ⟨x, hx⟩) hx

lemma sequenceLimit_eq_iff (T s x : V) :
    x = sequenceLimit T s ↔
      (IsHausdorff T ∧ IsSequenceLimit T s x) ∨
        (¬ (IsHausdorff T ∧ HasSequenceLimit T s) ∧ x = (∅ : V)) := by
  by_cases hp : IsHausdorff T ∧ HasSequenceLimit T s
  · have hpPair : sequenceLimitPairProperty (⟨T, s⟩ₖ : V) := by
      simpa [sequenceLimitPairProperty] using hp
    have hiff : x = sequenceLimit T s ↔ IsSequenceLimit T s x := by
      simpa [sequenceLimit, sequenceLimitPairProperty] using
        (Classical.extendedChoose!_eq_iff
          (h := sequenceLimitPair_existsUnique) (default := (∅ : V))
          (x := (⟨T, s⟩ₖ : V)) (y := x) hpPair)
    constructor
    · intro hxEq
      exact Or.inl ⟨hp.1, hiff.mp hxEq⟩
    · rintro (hxLim | hxDefault)
      · exact hiff.mpr hxLim.2
      · exact False.elim (hxDefault.1 hp)
  · have hpPair : ¬ sequenceLimitPairProperty (⟨T, s⟩ₖ : V) := by
      simpa [sequenceLimitPairProperty] using hp
    have hEqEmpty : sequenceLimit T s = (∅ : V) := by
      simpa [sequenceLimit] using
        (Classical.extendedchoose!_spec_not
          (h := sequenceLimitPair_existsUnique) (default := (∅ : V))
          (x := (⟨T, s⟩ₖ : V)) hpPair)
    constructor
    · intro hxEq
      exact Or.inr ⟨hp, by simpa [hEqEmpty] using hxEq⟩
    · rintro (hxLim | hxDefault)
      · exact False.elim (hp ⟨hxLim.1, ⟨x, hxLim.2⟩⟩)
      · simpa [hEqEmpty] using hxDefault.2

instance sequenceLimit_eq_definable :
    ℒₛₑₜ-relation₃[V] (fun x T s ↦ x = sequenceLimit T s) := by
  let R : V → V → V → Prop := fun x T s ↦
    (IsHausdorff T ∧ IsSequenceLimit T s x) ∨
      (¬ (IsHausdorff T ∧ HasSequenceLimit T s) ∧ x = (∅ : V))
  have hR : ℒₛₑₜ-relation₃[V] R := by
    change ℒₛₑₜ-relation₃[V] (fun x T s ↦
      (IsHausdorff T ∧ IsSequenceLimit T s x) ∨
        (¬ (IsHausdorff T ∧ HasSequenceLimit T s) ∧ x = (∅ : V)))
    definability
  have hEq : (fun x T s ↦ x = sequenceLimit T s) = R := by
    funext x T s
    exact propext (sequenceLimit_eq_iff T s x)
  exact hEq ▸ hR

instance sequenceLimit.definable : ℒₛₑₜ-function₂[V] sequenceLimit :=
  sequenceLimit_eq_definable

/-- The family of closed supersets of `A ∩ X` in the topological space `T`. -/
noncomputable def closedSupersets (T A : V) : V :=
  {C ∈ ℘ Topology.space T ; A ∩ Topology.space T ⊆ C ∧ IsClosed T C}

@[simp] lemma mem_closedSupersets_iff {T A C : V} :
    C ∈ closedSupersets T A ↔
      C ⊆ Topology.space T ∧
      A ∩ Topology.space T ⊆ C ∧
      IsClosed T C := by
  simp [closedSupersets, mem_power_iff]

instance closedSupersets.definable : ℒₛₑₜ-function₂[V] closedSupersets := by
  have hR : ℒₛₑₜ-relation₃[V] (fun S T A ↦ ∀ C : V,
      C ∈ S ↔ C ⊆ Topology.space T ∧ A ∩ Topology.space T ⊆ C ∧ IsClosed T C) := by
    definability
  have hEq : (fun S T A : V ↦ S = closedSupersets T A) =
      (fun S T A ↦ ∀ C : V,
        C ∈ S ↔ C ⊆ Topology.space T ∧ A ∩ Topology.space T ⊆ C ∧ IsClosed T C) := by
    funext S T A
    apply propext
    constructor
    · rintro rfl C
      exact mem_closedSupersets_iff
    · intro h
      ext C
      exact (h C).trans mem_closedSupersets_iff.symm
  change ℒₛₑₜ-relation₃[V] (fun S T A ↦ S = closedSupersets T A)
  exact hEq ▸ hR

/-- The closure of `A` in the topological space `T`. -/
noncomputable def closure (T A : V) : V :=
  ⋂ˢ closedSupersets T A

instance closure.definable : ℒₛₑₜ-function₂[V] closure := by
  change ℒₛₑₜ-function₂[V] (fun T A ↦ ⋂ˢ closedSupersets T A)
  definability

/-- `x` is a limit point of `A` in `T` when every neighborhood of `x` meets
`A \ {x}`. -/
def IsLimitPoint (T A x : V) : Prop :=
  x ∈ Topology.space T ∧
  ∀ U : V, IsNeighborhood T x U → IsNonempty (U ∩ (A \ {x}))

instance IsLimitPoint.definable : ℒₛₑₜ-relation₃[V] IsLimitPoint := by
  change ℒₛₑₜ-relation₃[V] (fun T A x ↦
    x ∈ Topology.space T ∧
    ∀ U : V, IsNeighborhood T x U → IsNonempty (U ∩ (A \ {x})))
  definability

/-- The derived set of `A` is the set of its limit points. -/
noncomputable def derivedSet (T A : V) : V :=
  {x ∈ Topology.space T ; IsLimitPoint T A x}

@[simp] lemma mem_derivedSet_iff {T A x : V} :
    x ∈ derivedSet T A ↔ IsLimitPoint T A x := by
  simp [derivedSet, IsLimitPoint]

/-- A subset of a topological space is perfect when it is closed and every point
of it is a limit point. -/
def IsPerfect (T A : V) : Prop :=
  IsClosed T A ∧ ∀ x : V, x ∈ A → IsLimitPoint T A x

instance IsPerfect.definable : ℒₛₑₜ-relation[V] IsPerfect := by
  change ℒₛₑₜ-relation[V] (fun T A ↦
    IsClosed T A ∧ ∀ x : V, x ∈ A → IsLimitPoint T A x)
  definability

/-- A closed set contains the limit of any sequence eventually contained in
it. Only comparison of two natural-number bounds is needed. -/
lemma IsSequenceLimit.mem_closed_of_eventually_mem {T s x C : V}
    (hx : IsSequenceLimit T s x) (hC : IsClosed T C)
    (hTail : ∃ N ∈ (ω : V), ∀ n ∈ (ω : V), N ⊆ n → s ‘ n ∈ C) :
    x ∈ C := by
  classical
  by_contra hxC
  rcases hx.eventually_mem_open hC.complement_mem
      (mem_sdiff_iff.mpr ⟨hx.point_mem_space, hxC⟩) with ⟨M, hM, hOut⟩
  rcases hTail with ⟨N, hN, hIn⟩
  letI : IsOrdinal M := IsOrdinal.nat hM
  letI : IsOrdinal N := IsOrdinal.nat hN
  rcases IsOrdinal.subset_or_supset (α := M) (β := N) with hMN | hNM
  · exact (mem_sdiff_iff.mp (hOut N hN hMN)).2 (hIn N hN (fun _ hz ↦ hz))
  · exact (mem_sdiff_iff.mp (hOut M hM (fun _ hz ↦ hz))).2 (hIn M hM hNM)

namespace IsPerfect

lemma isClosed {T A : V} (h : IsPerfect T A) :
    IsClosed T A := h.1

lemma subset_space {T A : V} (h : IsPerfect T A) :
    A ⊆ Topology.space T := h.isClosed.subset_space

lemma limitPoint {T A x : V} (h : IsPerfect T A) (hx : x ∈ A) :
    IsLimitPoint T A x := h.2 x hx

lemma open_neighborhood_meets_sdiff {T A x U : V}
    (hT : IsTopologicalSpace T) (hA : IsPerfect T A)
    (hxA : x ∈ A) (hU : U ∈ Topology.topology T) (hxU : x ∈ U) :
    IsNonempty (U ∩ (A \ {x})) := by
  have hN : IsNeighborhood T x U := IsNeighborhood.of_open hT hU hxU
  exact (hA.limitPoint hxA).2 U hN

lemma exists_other_mem_open {T A x U : V}
    (hT : IsTopologicalSpace T) (hA : IsPerfect T A)
    (hxA : x ∈ A) (hU : U ∈ Topology.topology T) (hxU : x ∈ U) :
    ∃ y : V, y ∈ U ∧ y ∈ A ∧ y ≠ x := by
  rcases hA.open_neighborhood_meets_sdiff hT hxA hU hxU with ⟨y, hy⟩
  rcases mem_inter_iff.mp hy with ⟨hyU, hyDiff⟩
  rcases mem_sdiff_iff.mp hyDiff with ⟨hyA, hyNotSingleton⟩
  refine ⟨y, hyU, hyA, ?_⟩
  intro hyx
  exact hyNotSingleton (by simp [hyx])

lemma open_nonempty_has_two_points {T A U : V}
    (hT : IsTopologicalSpace T) (hA : IsPerfect T A)
    (hU : U ∈ Topology.topology T) (hUA : IsNonempty (U ∩ A)) :
    ∃ x y : V, x ∈ U ∧ x ∈ A ∧ y ∈ U ∧ y ∈ A ∧ x ≠ y := by
  rcases hUA with ⟨x, hx⟩
  rcases mem_inter_iff.mp hx with ⟨hxU, hxA⟩
  rcases hA.exists_other_mem_open hT hxA hU hxU with
    ⟨y, hyU, hyA, hyx⟩
  exact ⟨x, y, hxU, hxA, hyU, hyA, fun hxy ↦ hyx hxy.symm⟩

lemma exists_disjoint_open_subsets {T A U : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsPerfect T A)
    (hU : U ∈ Topology.topology T) (hUA : IsNonempty (U ∩ A)) :
    ∃ O₀ P₀ : V,
      O₀ ∈ Topology.topology T ∧ P₀ ∈ Topology.topology T ∧
      O₀ ⊆ U ∧ P₀ ⊆ U ∧
      IsNonempty (O₀ ∩ A) ∧ IsNonempty (P₀ ∩ A) ∧ O₀ ∩ P₀ = ∅ := by
  rcases hA.open_nonempty_has_two_points hT hU hUA with
    ⟨x, y, hxU, hxA, hyU, hyA, hxy⟩
  have hxX : x ∈ Topology.space T := hA.subset_space x hxA
  have hyX : y ∈ Topology.space T := hA.subset_space y hyA
  rcases hHaus.exists_disjoint_open hxX hyX hxy with
    ⟨O, hOopen, hxO, P, hPopen, hyP, hOP⟩
  let V₀ : V := U ∩ O
  let W₀ : V := U ∩ P
  refine ⟨V₀, W₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hT.isTopologyOn.inter_mem hU hOopen
  · exact hT.isTopologyOn.inter_mem hU hPopen
  · intro z hz
    exact (mem_inter_iff.mp hz).1
  · intro z hz
    exact (mem_inter_iff.mp hz).1
  · exact ⟨x, mem_inter_iff.mpr ⟨mem_inter_iff.mpr ⟨hxU, hxO⟩, hxA⟩⟩
  · exact ⟨y, mem_inter_iff.mpr ⟨mem_inter_iff.mpr ⟨hyU, hyP⟩, hyA⟩⟩
  · apply subset_empty_iff_eq_empty.mp
    intro z hz
    rcases mem_inter_iff.mp hz with ⟨hzV, hzW⟩
    have hzOP : z ∈ O ∩ P := by
      exact mem_inter_iff.mpr ⟨(mem_inter_iff.mp hzV).2, (mem_inter_iff.mp hzW).2⟩
    rw [hOP] at hzOP
    exact hzOP

end IsPerfect

namespace IsTopologicalSpace

lemma closed_empty {T : V} (hT : IsTopologicalSpace T) :
    IsClosed T (∅ : V) := by
  refine ⟨empty_subset _, ?_⟩
  simpa using hT.space_mem_topology

lemma closed_space {T : V} (hT : IsTopologicalSpace T) :
    IsClosed T (Topology.space T) := by
  refine ⟨fun x hx ↦ hx, ?_⟩
  have hEq : Topology.space T \ Topology.space T = (∅ : V) := by
    ext x
    simp
  simpa [hEq] using hT.empty_mem_topology

lemma sdiff_isClosed {T U : V} (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology T) :
    IsClosed T (Topology.space T \ U) := by
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  have hUsub : U ⊆ Topology.space T := hT.isTopologyOn.member_subset_space hU
  have hEq : Topology.space T \ (Topology.space T \ U) = U := by
    ext x
    constructor
    · intro hx
      rcases mem_sdiff_iff.mp hx with ⟨hxX, hxNot⟩
      by_contra hxU
      exact hxNot (mem_sdiff_iff.mpr ⟨hxX, hxU⟩)
    · intro hx
      refine mem_sdiff_iff.mpr ⟨hUsub x hx, ?_⟩
      intro hxDiff
      exact (mem_sdiff_iff.mp hxDiff).2 hx
  simpa [hEq] using hU

lemma sInter_isClosed {T 𝒞 : V} (hT : IsTopologicalSpace T)
    (h𝒞 : ∀ C : V, C ∈ 𝒞 → IsClosed T C) :
    IsClosed T (⋂ˢ 𝒞) := by
  classical
  by_cases hne : IsNonempty 𝒞
  · letI : IsNonempty 𝒞 := hne
    have hsubX : ⋂ˢ 𝒞 ⊆ Topology.space T := by
      rcases hne with ⟨C, hC⟩
      exact subset_trans (sInter_subset_of_mem_of_nonempty (x := C) (y := 𝒞) hC)
        (h𝒞 C hC).subset_space
    let 𝒰 : V := {U ∈ ℘ Topology.space T ; ∃ C : V, C ∈ 𝒞 ∧ U = Topology.space T \ C}
    have h𝒰sub : 𝒰 ⊆ Topology.topology T := by
      intro U hU
      rcases (mem_sep_iff.mp hU).2 with ⟨C, hC, rfl⟩
      exact (h𝒞 C hC).complement_mem
    have hEq : Topology.space T \ ⋂ˢ 𝒞 = ⋃ˢ 𝒰 := by
      ext x
      constructor
      · intro hx
        rcases mem_sdiff_iff.mp hx with ⟨hxX, hxNotInter⟩
        have hxWitness : ∃ C : V, C ∈ 𝒞 ∧ x ∉ C := by
          by_contra hNo
          apply hxNotInter
          rw [mem_sInter_iff_of_nonempty]
          intro C hC
          by_contra hxC
          exact hNo ⟨C, hC, hxC⟩
        rcases hxWitness with ⟨C, hC, hxC⟩
        refine mem_sUnion_iff.mpr ⟨Topology.space T \ C, ?_, ?_⟩
        · refine mem_sep_iff.mpr ?_
          refine ⟨?_, ⟨C, hC, rfl⟩⟩
          exact mem_power_iff.mpr (fun z hz ↦ (mem_sdiff_iff.mp hz).1)
        · exact mem_sdiff_iff.mpr ⟨hxX, hxC⟩
      · intro hx
        rcases mem_sUnion_iff.mp hx with ⟨U, hU, hxU⟩
        rcases (mem_sep_iff.mp hU).2 with ⟨C, hC, rfl⟩
        refine mem_sdiff_iff.mpr ⟨(mem_sdiff_iff.mp hxU).1, ?_⟩
        intro hxInter
        have hxC : x ∈ C := by
          rw [mem_sInter_iff_of_nonempty] at hxInter
          exact hxInter C hC
        exact (mem_sdiff_iff.mp hxU).2 hxC
    refine ⟨hsubX, ?_⟩
    rw [hEq]
    exact hT.isTopologyOn.sUnion_mem h𝒰sub
  · have hEq : 𝒞 = (∅ : V) := by
      apply subset_empty_iff_eq_empty.mp
      intro x hx
      exact (hne ⟨x, hx⟩).elim
    simpa [hEq] using hT.closed_empty

lemma closedSupersets_nonempty {T A : V} (hT : IsTopologicalSpace T) :
    IsNonempty (closedSupersets T A) := by
  refine ⟨Topology.space T, (mem_closedSupersets_iff (T := T) (A := A)
    (C := Topology.space T)).2 ?_⟩
  refine ⟨fun x hx ↦ hx, ?_, hT.closed_space⟩
  intro x hx
  exact (mem_inter_iff.mp hx).2

lemma subset_closure {T A : V} (hT : IsTopologicalSpace T) :
    A ∩ Topology.space T ⊆ closure T A := by
  letI : IsNonempty (closedSupersets T A) := hT.closedSupersets_nonempty (A := A)
  intro x hx
  rw [closure, mem_sInter_iff_of_nonempty]
  intro C hC
  exact (mem_closedSupersets_iff (T := T) (A := A) (C := C)).mp hC |>.2.1 x hx

lemma closure_isClosed {T A : V} (hT : IsTopologicalSpace T) :
    IsClosed T (closure T A) := by
  refine hT.sInter_isClosed ?_
  intro C hC
  exact (mem_closedSupersets_iff (T := T) (A := A) (C := C)).mp hC |>.2.2

lemma mem_closure_iff {T A x : V} (hT : IsTopologicalSpace T) :
    x ∈ closure T A ↔
      x ∈ Topology.space T ∧
      ∀ U : V, IsNeighborhood T x U → IsNonempty (U ∩ A) := by
  constructor
  · intro hx
    have hxX : x ∈ Topology.space T := (hT.closure_isClosed (A := A)).subset_space x hx
    refine ⟨hxX, ?_⟩
    intro U hU
    rcases hU.2 with ⟨V, hV, hxV, hVU⟩
    by_contra hUA
    have hCover : A ∩ Topology.space T ⊆ Topology.space T \ V := by
      intro a ha
      refine mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp ha).2, ?_⟩
      intro haV
      apply hUA
      exact ⟨a, mem_inter_iff.mpr ⟨hVU a haV, (mem_inter_iff.mp ha).1⟩⟩
    have hCompClosed : IsClosed T (Topology.space T \ V) := hT.sdiff_isClosed hV
    have hCompMem : Topology.space T \ V ∈ closedSupersets T A := by
      refine (mem_closedSupersets_iff (T := T) (A := A)
        (C := Topology.space T \ V)).2 ?_
      refine ⟨fun z hz ↦ (mem_sdiff_iff.mp hz).1, hCover, hCompClosed⟩
    letI : IsNonempty (closedSupersets T A) := hT.closedSupersets_nonempty (A := A)
    have hxComp : x ∈ Topology.space T \ V := by
      rw [closure, mem_sInter_iff_of_nonempty] at hx
      exact hx _ hCompMem
    exact (mem_sdiff_iff.mp hxComp).2 hxV
  · rintro ⟨hxX, hx⟩
    letI : IsNonempty (closedSupersets T A) := hT.closedSupersets_nonempty (A := A)
    rw [closure, mem_sInter_iff_of_nonempty]
    intro C hC
    rcases (mem_closedSupersets_iff (T := T) (A := A) (C := C)).mp hC with
      ⟨hCX, hAXC, hCclosed⟩
    by_contra hxC
    have hN : IsNeighborhood T x (Topology.space T \ C) := by
      refine ⟨fun z hz ↦ (mem_sdiff_iff.mp hz).1, ?_⟩
      refine ⟨Topology.space T \ C, hCclosed.complement_mem, ?_, fun z hz ↦ hz⟩
      exact mem_sdiff_iff.mpr ⟨hxX, hxC⟩
    rcases hx (Topology.space T \ C) hN with ⟨a, ha⟩
    rcases mem_inter_iff.mp ha with ⟨haDiff, haA⟩
    have haAX : a ∈ A ∩ Topology.space T := by
      exact mem_inter_iff.mpr ⟨haA, (mem_sdiff_iff.mp haDiff).1⟩
    have haC : a ∈ C := hAXC a haAX
    exact (mem_sdiff_iff.mp haDiff).2 haC

lemma closure_mono {T A B : V} (hT : IsTopologicalSpace T) (hAB : A ⊆ B) :
    closure T A ⊆ closure T B := by
  intro x hx
  rcases hT.mem_closure_iff.mp hx with ⟨hxX, hxMeet⟩
  apply hT.mem_closure_iff.mpr
  refine ⟨hxX, ?_⟩
  intro U hU
  rcases hxMeet U hU with ⟨y, hy⟩
  exact ⟨y, mem_inter_iff.mpr ⟨(mem_inter_iff.mp hy).1, hAB y (mem_inter_iff.mp hy).2⟩⟩

lemma closure_eq_neighborhoods {T A : V} (hT : IsTopologicalSpace T) :
    closure T A =
      {x ∈ Topology.space T ; ∀ U : V, IsNeighborhood T x U → IsNonempty (U ∩ A)} := by
  ext x
  rw [mem_closure_iff hT]
  simp

end IsTopologicalSpace

/-- A subset of a topological space is dense when every neighborhood of every
point of the space meets it. -/
def IsDense (T A : V) : Prop :=
  A ⊆ Topology.space T ∧
  ∀ x : V, x ∈ Topology.space T →
    ∀ U : V, IsNeighborhood T x U → IsNonempty (U ∩ A)

instance IsDense.definable : ℒₛₑₜ-relation[V] IsDense := by
  change ℒₛₑₜ-relation[V] (fun T A ↦
    A ⊆ Topology.space T ∧
    ∀ x : V, x ∈ Topology.space T →
      ∀ U : V, IsNeighborhood T x U → IsNonempty (U ∩ A))
  definability

namespace IsDense

lemma subset_space {T A : V} (h : IsDense T A) :
    A ⊆ Topology.space T := h.1

lemma meets_neighborhood {T A x U : V} (h : IsDense T A)
    (hx : x ∈ Topology.space T) (hU : IsNeighborhood T x U) :
    IsNonempty (U ∩ A) :=
  h.2 x hx U hU

lemma closure_eq_space {T A : V} (h : IsDense T A)
    (hT : IsTopologicalSpace T) :
    closure T A = Topology.space T := by
  ext x
  constructor
  · intro hx
    exact (hT.closure_isClosed (A := A)).subset_space x hx
  · intro hx
    rw [hT.mem_closure_iff]
    exact ⟨hx, h.2 x hx⟩

end IsDense

/-- A topological space is separable when it has a countable dense subset. -/
def IsSeparable (T : V) : Prop :=
  ∃ D : V, D ≤# (ω : V) ∧ IsDense T D

instance IsSeparable.definable : ℒₛₑₜ-predicate[V] IsSeparable := by
  letI : ℒₛₑₜ-relation[V] CardLE := CardLE.definable
  change ℒₛₑₜ-predicate[V] (fun T ↦ ∃ D : V, D ≤# (ω : V) ∧ IsDense T D)
  definability

namespace IsSeparable

lemma exists_countable_dense {T : V} (h : IsSeparable T) :
    ∃ D : V, D ≤# (ω : V) ∧ IsDense T D := h

end IsSeparable

/-- An `ω`-sequence whose range is dense, phrased in the closure-equality form. -/
def IsDenseSequenceIn (T s : V) : Prop :=
  IsSequenceIn T s ∧ closure T (range s) = Topology.space T

namespace IsDenseSequenceIn

lemma sequence {T s : V} (h : IsDenseSequenceIn T s) :
    IsSequenceIn T s := h.1

lemma closure_eq_space {T s : V} (h : IsDenseSequenceIn T s) :
    closure T (range s) = Topology.space T := h.2

lemma dense {T s : V} (h : IsDenseSequenceIn T s)
    (hT : IsTopologicalSpace T) :
    IsDense T (range s) := by
  refine ⟨?_, ?_⟩
  · exact range_subset_of_mem_function h.sequence.mem_function
  · intro x hx U hU
    have hxClosure : x ∈ closure T (range s) := by
      simpa [h.closure_eq_space] using hx
    exact ((hT.mem_closure_iff (A := range s) (x := x)).mp hxClosure).2 U hU

end IsDenseSequenceIn

lemma range_identity_eq (X : V) :
    range (identity X) = X := by
  ext y
  constructor
  · intro hy
    rcases mem_range_iff.mp hy with ⟨x, hxy⟩
    rcases kpair_mem_identity_iff.mp hxy with ⟨hxX, hxyEq⟩
    simpa [hxyEq] using hxX
  · intro hy
    exact mem_range_iff.mpr
      ⟨y, kpair_mem_identity_iff.mpr ⟨hy, rfl⟩⟩

lemma space_isDense (T : V) :
    IsDense T (Topology.space T) := by
  refine ⟨fun _ hx ↦ hx, ?_⟩
  intro x hx U hU
  exact ⟨x, mem_inter_iff.mpr ⟨hU.mem, hx⟩⟩

lemma isDenseSequenceIn_of_range_eq_space {T s : V}
    (hT : IsTopologicalSpace T) (hs : IsSequenceIn T s)
    (hrange : range s = Topology.space T) :
    IsDenseSequenceIn T s := by
  refine ⟨hs, ?_⟩
  rw [hrange]
  exact (space_isDense (V := V) T).closure_eq_space hT

/-- A family of pre-chosen dense `ω`-sequences, one for each index. -/
def IsDenseSequenceFamilyOn (F E I : V) : Prop :=
  IsFunction E ∧ domain E = I ∧
    ∀ i : V, i ∈ I → IsDenseSequenceIn (F ‘ i) (E ‘ i)

namespace IsDenseSequenceFamilyOn

lemma isFunction {F E I : V} (h : IsDenseSequenceFamilyOn F E I) :
    IsFunction E := h.1

lemma domain_eq {F E I : V} (h : IsDenseSequenceFamilyOn F E I) :
    domain E = I := h.2.1

lemma value {F E I i : V} (h : IsDenseSequenceFamilyOn F E I) (hi : i ∈ I) :
    IsDenseSequenceIn (F ‘ i) (E ‘ i) :=
  h.2.2 i hi

lemma value_dense_of_isTopologicalSpace {F E I i : V}
    (h : IsDenseSequenceFamilyOn F E I) (hi : i ∈ I)
    (hTi : IsTopologicalSpace (F ‘ i)) :
    IsDense (F ‘ i) (range (E ‘ i)) :=
  (h.value hi).dense hTi

end IsDenseSequenceFamilyOn

/-- The coordinate value used by a finite-prefix dense product point. -/
noncomputable def denseSequencePrefixValue (E N c i : V) : V := by
  classical
  exact if i ∈ N then (E ‘ i) ‘ (c ‘ i) else (E ‘ i) ‘ (0 : V)

lemma denseSequencePrefixValue_eq_iff {y E N c i : V} :
    y = denseSequencePrefixValue E N c i ↔
      (i ∈ N ∧ y = (E ‘ i) ‘ (c ‘ i)) ∨
        (i ∉ N ∧ y = (E ‘ i) ‘ (0 : V)) := by
  classical
  by_cases hi : i ∈ N
  · simp [denseSequencePrefixValue, hi]
  · simp [denseSequencePrefixValue, hi]

instance denseSequencePrefixValue.definable :
    ℒₛₑₜ-function₄[V] denseSequencePrefixValue := by
  let R : V → V → V → V → V → Prop := fun y E N c i ↦
    (i ∈ N ∧ y = (E ‘ i) ‘ (c ‘ i)) ∨
      (i ∉ N ∧ y = (E ‘ i) ‘ (0 : V))
  have hR : ℒₛₑₜ-relation₅[V] R := by
    dsimp [R]
    definability
  have hEq : (fun y E N c i : V ↦ y = denseSequencePrefixValue E N c i) = R := by
    funext y E N c i
    exact propext (denseSequencePrefixValue_eq_iff (V := V)
      (y := y) (E := E) (N := N) (c := c) (i := i))
  show ℒₛₑₜ-relation₅[V] (fun y E N c i : V ↦
    y = denseSequencePrefixValue E N c i)
  exact hEq ▸ hR

lemma denseSequencePrefixValue_of_mem {E N c i : V} (hi : i ∈ N) :
    denseSequencePrefixValue E N c i = (E ‘ i) ‘ (c ‘ i) := by
  classical
  simp [denseSequencePrefixValue, hi]

lemma denseSequencePrefixValue_of_not_mem {E N c i : V} (hi : i ∉ N) :
    denseSequencePrefixValue E N c i = (E ‘ i) ‘ (0 : V) := by
  classical
  simp [denseSequencePrefixValue, hi]

/-- The product point determined by a finite prefix of dense-sequence choices:
on `i ∈ N` it uses `(E i) (c i)`, and afterward it uses the default
`(E i) 0`. -/
noncomputable def denseSequencePrefixProductPoint [V ⊧ₘ* 𝗭𝗙] (E N c : V) : V := by
  classical
  let G : V → V := fun i ↦ denseSequencePrefixValue E N c i
  have hGdef : ℒₛₑₜ-function₁[V] G := by
    let R : V → V → Prop := fun y i ↦
      (i ∈ N ∧ y = (E ‘ i) ‘ (c ‘ i)) ∨
        (i ∉ N ∧ y = (E ‘ i) ‘ (0 : V))
    have hR : ℒₛₑₜ-relation[V] R := by
      dsimp [R]
      definability
    have hEq : (fun y i : V ↦ y = G i) = R := by
      funext y i
      exact propext (by
        dsimp [G, R]
        exact denseSequencePrefixValue_eq_iff (V := V)
          (y := y) (E := E) (N := N) (c := c) (i := i))
    show ℒₛₑₜ-relation[V] (fun y i : V ↦ y = G i)
    exact hEq ▸ hR
  exact Classical.choose <|
    replacement_graph_exists_on_of_definableFunction
      (X := (ω : V)) (F := G) hGdef

lemma denseSequencePrefixProductPoint_spec [V ⊧ₘ* 𝗭𝗙] (E N c : V) :
    IsFunction (denseSequencePrefixProductPoint E N c) ∧
      domain (denseSequencePrefixProductPoint E N c) = (ω : V) ∧
      ∀ i ∈ (ω : V), ∀ y,
        ⟨i, y⟩ₖ ∈ denseSequencePrefixProductPoint E N c ↔
          y = denseSequencePrefixValue E N c i := by
  classical
  let G : V → V := fun i ↦ denseSequencePrefixValue E N c i
  have hGdef : ℒₛₑₜ-function₁[V] G := by
    let R : V → V → Prop := fun y i ↦
      (i ∈ N ∧ y = (E ‘ i) ‘ (c ‘ i)) ∨
        (i ∉ N ∧ y = (E ‘ i) ‘ (0 : V))
    have hR : ℒₛₑₜ-relation[V] R := by
      dsimp [R]
      definability
    have hEq : (fun y i : V ↦ y = G i) = R := by
      funext y i
      exact propext (by
        dsimp [G, R]
        exact denseSequencePrefixValue_eq_iff (V := V)
          (y := y) (E := E) (N := N) (c := c) (i := i))
    show ℒₛₑₜ-relation[V] (fun y i : V ↦ y = G i)
    exact hEq ▸ hR
  simpa [denseSequencePrefixProductPoint, G] using
    (Classical.choose_spec <|
      replacement_graph_exists_on_of_definableFunction
        (X := (ω : V)) (F := G) hGdef)

lemma denseSequencePrefixProductPoint_value [V ⊧ₘ* 𝗭𝗙]
    (E N c i : V) (hi : i ∈ (ω : V)) :
    (denseSequencePrefixProductPoint E N c) ‘ i =
      denseSequencePrefixValue E N c i := by
  have hspec := denseSequencePrefixProductPoint_spec (V := V) E N c
  letI : IsFunction (denseSequencePrefixProductPoint E N c) := hspec.1
  have hidom : i ∈ domain (denseSequencePrefixProductPoint E N c) := by
    rw [hspec.2.1]
    exact hi
  exact (IsFunction.value_eq_iff_kpair_mem
    (f := denseSequencePrefixProductPoint E N c) (x := i)
    (y := denseSequencePrefixValue E N c i) hidom).2
      ((hspec.2.2 i hi (denseSequencePrefixValue E N c i)).2 rfl)

lemma denseSequencePrefixProductPoint_eq_iff [V ⊧ₘ* 𝗭𝗙] {p E N c : V} :
    p = denseSequencePrefixProductPoint E N c ↔
      IsFunction p ∧ domain p = (ω : V) ∧
        ∀ i ∈ (ω : V), ∀ y,
          ⟨i, y⟩ₖ ∈ p ↔ y = denseSequencePrefixValue E N c i := by
  constructor
  · intro h
    subst h
    exact denseSequencePrefixProductPoint_spec (V := V) E N c
  · intro hp
    have hspec := denseSequencePrefixProductPoint_spec (V := V) E N c
    ext q
    constructor
    · intro hq
      letI : IsFunction p := hp.1
      have hfun : p ∈ range p ^ domain p := IsFunction.mem_function p
      rcases show ∃ i ∈ domain p, ∃ y ∈ range p, q = ⟨i, y⟩ₖ from by
          simpa [mem_prod_iff] using subset_prod_of_mem_function hfun _ hq with
        ⟨i, hiDom, y, _hyRange, rfl⟩
      have hiω : i ∈ (ω : V) := by
        rw [hp.2.1] at hiDom
        exact hiDom
      have hyEq : y = denseSequencePrefixValue E N c i :=
        (hp.2.2 i hiω y).1 hq
      exact (hspec.2.2 i hiω y).2 hyEq
    · intro hq
      letI : IsFunction (denseSequencePrefixProductPoint E N c) := hspec.1
      have hfun : denseSequencePrefixProductPoint E N c ∈
          range (denseSequencePrefixProductPoint E N c) ^
            domain (denseSequencePrefixProductPoint E N c) :=
        IsFunction.mem_function (denseSequencePrefixProductPoint E N c)
      rcases show ∃ i ∈ domain (denseSequencePrefixProductPoint E N c),
          ∃ y ∈ range (denseSequencePrefixProductPoint E N c),
            q = ⟨i, y⟩ₖ from by
          simpa [mem_prod_iff] using subset_prod_of_mem_function hfun _ hq with
        ⟨i, hiDom, y, _hyRange, rfl⟩
      have hiω : i ∈ (ω : V) := by
        rw [hspec.2.1] at hiDom
        exact hiDom
      have hyEq : y = denseSequencePrefixValue E N c i :=
        (hspec.2.2 i hiω y).1 hq
      exact (hp.2.2 i hiω y).2 hyEq

instance denseSequencePrefixProductPoint.definable [V ⊧ₘ* 𝗭𝗙] :
    ℒₛₑₜ-function₃[V] denseSequencePrefixProductPoint := by
  let R : V → V → V → V → Prop := fun p E N c ↦
    IsFunction p ∧ domain p = (ω : V) ∧
      ∀ i ∈ (ω : V), ∀ y,
        ⟨i, y⟩ₖ ∈ p ↔
          (i ∈ N ∧ y = (E ‘ i) ‘ (c ‘ i)) ∨
            (i ∉ N ∧ y = (E ‘ i) ‘ (0 : V))
  have hR : ℒₛₑₜ-relation₄[V] R := by
    dsimp [R]
    definability
  have hEq : (fun p E N c : V ↦ p = denseSequencePrefixProductPoint E N c) = R := by
    funext p E N c
    apply propext
    rw [denseSequencePrefixProductPoint_eq_iff (V := V)
      (p := p) (E := E) (N := N) (c := c)]
    constructor
    · intro h
      refine ⟨h.1, h.2.1, ?_⟩
      intro i hi y
      exact (h.2.2 i hi y).trans
        (denseSequencePrefixValue_eq_iff (V := V)
          (y := y) (E := E) (N := N) (c := c) (i := i))
    · intro h
      refine ⟨h.1, h.2.1, ?_⟩
      intro i hi y
      exact (h.2.2 i hi y).trans
        (denseSequencePrefixValue_eq_iff (V := V)
          (y := y) (E := E) (N := N) (c := c) (i := i)).symm
  show ℒₛₑₜ-relation₄[V] (fun p E N c : V ↦
    p = denseSequencePrefixProductPoint E N c)
  exact hEq ▸ hR

/-- The discrete topology on `X` is the full power set of `X`. -/
noncomputable def discreteTopology (X : V) : V := ℘ X

instance discreteTopology.definable : ℒₛₑₜ-function₁[V] discreteTopology := by
  simpa [discreteTopology] using (show ℒₛₑₜ-function₁[V] power from inferInstance)

@[simp] lemma mem_discreteTopology_iff {X U : V} :
    U ∈ discreteTopology X ↔ U ⊆ X := by
  simp [discreteTopology, mem_power_iff]

lemma discreteTopology_isTopologyOn (X : V) :
    IsTopologyOn (discreteTopology X) X := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    simpa [discreteTopology] using hU
  · simp [discreteTopology]
  · simp [discreteTopology]
  · intro 𝒰 h𝒰
    have h𝒰sub : 𝒰 ⊆ discreteTopology X := mem_power_iff.mp h𝒰
    refine (mem_discreteTopology_iff (X := X) (U := ⋃ˢ 𝒰)).2 ?_
    intro x hx
    rcases mem_sUnion_iff.mp hx with ⟨U, hU𝒰, hxU⟩
    exact (mem_discreteTopology_iff (X := X) (U := U)).mp (h𝒰sub U hU𝒰) x hxU
  · intro U hU W hW
    refine (mem_discreteTopology_iff (X := X) (U := U ∩ W)).2 ?_
    intro x hx
    exact (mem_discreteTopology_iff (X := X) (U := U)).mp hU x (mem_inter_iff.mp hx).1

/-- The set-theoretic discrete space on `X`. -/
noncomputable def discreteSpace (X : V) : V :=
  Topology.mk X (discreteTopology X)

instance discreteSpace.definable : ℒₛₑₜ-function₁[V] discreteSpace := by
  change ℒₛₑₜ-function₁[V] (fun X ↦ Topology.mk X (discreteTopology X))
  definability

@[simp] lemma space_discreteSpace (X : V) :
    Topology.space (discreteSpace X) = X := by
  simp [discreteSpace]

@[simp] lemma topology_discreteSpace (X : V) :
    Topology.topology (discreteSpace X) = discreteTopology X := by
  simp [discreteSpace]

lemma discreteSpace_isTopologicalSpace (X : V) :
    IsTopologicalSpace (discreteSpace X) := by
  show IsTopologyOn (Topology.topology (discreteSpace X)) (Topology.space (discreteSpace X))
  simpa [discreteSpace] using discreteTopology_isTopologyOn (V := V) X

lemma exists_denseSequenceIn_discreteSpace_of_subset_omega [V ⊧ₘ* 𝗭𝗙]
    {X a : V} (hXω : X ⊆ (ω : V)) (ha : a ∈ X) :
    ∃ s : V, IsDenseSequenceIn (discreteSpace X) s := by
  let R : V → V → Prop := fun n y ↦
    (n ∈ X ∧ y = n) ∨ (n ∉ X ∧ y = a)
  have hR : ℒₛₑₜ-relation[V] R := by
    dsimp [R]
    definability
  have hfun : ∀ n : V, n ∈ (ω : V) → ∃! y : V, R n y := by
    intro n _hnω
    by_cases hnX : n ∈ X
    · refine ⟨n, Or.inl ⟨hnX, rfl⟩, ?_⟩
      intro y hy
      rcases hy with ⟨_hyX, rfl⟩ | ⟨hnNotX, rfl⟩
      · rfl
      · exact False.elim (hnNotX hnX)
    · refine ⟨a, Or.inr ⟨hnX, rfl⟩, ?_⟩
      intro y hy
      rcases hy with ⟨hnX', rfl⟩ | ⟨_hnNotX, rfl⟩
      · exact False.elim (hnX hnX')
      · rfl
  rcases replacement_graph_exists_on_of_definableRelation
      (X := (ω : V)) R hR hfun with
    ⟨s, hsFunc, hsDomain, hsGraph⟩
  letI : IsFunction s := hsFunc
  have hsMem : s ∈ X ^ (ω : V) := by
    refine mem_function.intro ?_ ?_
    · intro p hp
      rcases show ∃ n ∈ domain s, ∃ y ∈ range s, p = ⟨n, y⟩ₖ from by
          simpa [mem_prod_iff] using
            subset_prod_of_mem_function (IsFunction.mem_function s) p hp with
        ⟨n, hnDom, y, _hyRange, rfl⟩
      have hnω : n ∈ (ω : V) := by
        simpa [hsDomain] using hnDom
      have hRny : R n y := (hsGraph n hnω y).1 hp
      have hyX : y ∈ X := by
        rcases hRny with ⟨hnX, rfl⟩ | ⟨_hnNotX, rfl⟩
        · exact hnX
        · exact ha
      exact mem_prod_iff.mpr ⟨n, hnω, y, hyX, rfl⟩
    · intro n hnω
      rcases hfun n hnω with ⟨y, hRy, hyUnique⟩
      refine ExistsUnique.intro y ((hsGraph n hnω y).2 hRy) ?_
      intro y' hy'
      exact hyUnique y' ((hsGraph n hnω y').1 hy')
  have hsSeq : IsSequenceIn (discreteSpace X) s := by
    simpa [IsSequenceIn] using hsMem
  have hRange : range s = X := by
    apply subset_antisymm
    · intro y hyRange
      rcases mem_range_iff.mp hyRange with ⟨n, hny⟩
      have hnω : n ∈ (ω : V) := by
        have hnDom : n ∈ domain s := mem_domain_of_kpair_mem hny
        simpa [hsDomain] using hnDom
      have hRny : R n y := (hsGraph n hnω y).1 hny
      rcases hRny with ⟨hnX, rfl⟩ | ⟨_hnNotX, rfl⟩
      · exact hnX
      · exact ha
    · intro y hyX
      have hyω : y ∈ (ω : V) := hXω y hyX
      exact mem_range_iff.mpr
        ⟨y, (hsGraph y hyω y).2 (Or.inl ⟨hyX, rfl⟩)⟩
  exact ⟨s, isDenseSequenceIn_of_range_eq_space
    (V := V) (T := discreteSpace X) (s := s)
    (discreteSpace_isTopologicalSpace (V := V) X) hsSeq (by simpa using hRange)⟩

/-- A subbasis on `X` is a collection of sets whose union is `X`. -/
def IsSubbasisOn (S X : V) : Prop :=
  ⋃ˢ S = X

instance IsSubbasisOn.definable : ℒₛₑₜ-relation[V] IsSubbasisOn := by
  change ℒₛₑₜ-relation[V] (fun S X ↦ ⋃ˢ S = X)
  definability

namespace IsSubbasisOn

lemma sUnion_eq_space {S X : V} (h : IsSubbasisOn S X) :
    ⋃ˢ S = X := h

lemma cover {S X x : V} (h : IsSubbasisOn S X) (hx : x ∈ X) :
    ∃ U : V, U ∈ S ∧ x ∈ U := by
  have hxS : x ∈ ⋃ˢ S := by simpa [h.symm] using hx
  exact mem_sUnion_iff.mp hxS

lemma member_subset_space {S X U : V} (h : IsSubbasisOn S X) (hU : U ∈ S) :
    U ⊆ X := by
  intro x hx
  have hxS : x ∈ ⋃ˢ S := mem_sUnion_iff.mpr ⟨U, hU, hx⟩
  rw [h] at hxS
  exact hxS

end IsSubbasisOn

/-- A basis on `X` is a cover of `X` by subsets of `X` satisfying the usual
local intersection-refinement axiom. -/
def IsBasisOn (B X : V) : Prop :=
  B ⊆ ℘ X ∧
  (∀ x : V, x ∈ X → ∃ U : V, U ∈ B ∧ x ∈ U) ∧
  ∀ U : V, U ∈ B → ∀ W : V, W ∈ B → ∀ x : V, x ∈ U ∩ W →
    ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U ∩ W

instance IsBasisOn.definable : ℒₛₑₜ-relation[V] IsBasisOn := by
  change ℒₛₑₜ-relation[V] (fun B X ↦
    B ⊆ ℘ X ∧
    (∀ x : V, x ∈ X → ∃ U : V, U ∈ B ∧ x ∈ U) ∧
    ∀ U : V, U ∈ B → ∀ W : V, W ∈ B → ∀ x : V, x ∈ U ∩ W →
      ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U ∩ W)
  definability --slow

namespace IsBasisOn

lemma subset_power {B X : V} (h : IsBasisOn B X) : B ⊆ ℘ X := h.1

lemma cover {B X : V} (h : IsBasisOn B X) :
    ∀ x : V, x ∈ X → ∃ U : V, U ∈ B ∧ x ∈ U :=
  h.2.1

lemma inter_refine {B X U W x : V} (h : IsBasisOn B X)
    (hU : U ∈ B) (hW : W ∈ B) (hx : x ∈ U ∩ W) :
    ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U ∩ W :=
  h.2.2 U hU W hW x hx

lemma member_subset_space {B X U : V} (h : IsBasisOn B X) (hU : U ∈ B) :
    U ⊆ X := by
  exact mem_power_iff.mp (h.subset_power U hU)

lemma isSubbasisOn {B X : V} (h : IsBasisOn B X) :
    IsSubbasisOn B X := by
  ext x
  constructor
  · intro hx
    rcases mem_sUnion_iff.mp hx with ⟨U, hU, hxU⟩
    exact (IsBasisOn.member_subset_space (B := B) (X := X) (U := U) h hU) x hxU
  · intro hx
    rcases h.cover x hx with ⟨U, hU, hxU⟩
    exact mem_sUnion_iff.mpr ⟨U, hU, hxU⟩

end IsBasisOn

private lemma singleton_isFinite (x : V) : IsFinite ({x} : V) := by
  let f : V := ({⟨x, 0⟩ₖ} : V)
  have hfFun : f ∈ (1 : V) ^ ({x} : V) := by
    apply mem_function.intro
    · intro p hp
      have hpEq : p = ⟨x, 0⟩ₖ := by simpa [f] using hp
      subst hpEq
      simp [one_def]
    · intro z hz
      have hzEq : z = x := by simpa using hz
      subst hzEq
      refine ExistsUnique.intro 0 ?_ ?_
      · simp [f]
      · intro y hy
        have hxy : ⟨z, y⟩ₖ = ⟨z, 0⟩ₖ := by simpa [f] using hy
        exact (kpair_inj hxy).2
  have hfInj : Injective f := by
    intro x₁ x₂ y hx₁y hx₂y
    have h₁ : ⟨x₁, y⟩ₖ = ⟨x, 0⟩ₖ := by simpa [f] using hx₁y
    have h₂ : ⟨x₂, y⟩ₖ = ⟨x, 0⟩ₖ := by simpa [f] using hx₂y
    exact (kpair_inj (h₁.trans h₂.symm)).1
  have hfRange : range f = (1 : V) := by
    ext y
    constructor
    · intro hyR
      rcases mem_range_iff.mp hyR with ⟨u, huy⟩
      have hEq : ⟨u, y⟩ₖ = ⟨x, 0⟩ₖ := by simpa [f] using huy
      have hy0 : y = 0 := (kpair_inj hEq).2
      simp [hy0, one_def]
    · intro hy1
      have hy0 : y = 0 := by simpa [one_def] using hy1
      subst hy0
      exact mem_range_iff.mpr ⟨x, by simp [f]⟩
  exact ⟨1, one_mem_ω, CardEQ.of_bijective ⟨hfFun, hfInj, hfRange⟩⟩

/-- The family of nonempty finite intersections of members of `S` on `X`. -/
noncomputable def finiteIntersections (S X : V) : V :=
  {U ∈ ℘ X ; ∃ F : V, F ⊆ S ∧ IsFinite F ∧ IsNonempty F ∧ U = ⋂ˢ F}

instance finiteIntersections_eq_definable :
    ℒₛₑₜ-relation₃[V] (fun T S X ↦ T = finiteIntersections S X) := by
  let R : V → V → V → Prop := fun T S X ↦
    ∀ U : V, U ∈ T ↔ U ∈ ℘ X ∧ ∃ F : V, F ⊆ S ∧ IsFinite F ∧ IsNonempty F ∧ U = ⋂ˢ F
  have hR : ℒₛₑₜ-relation₃[V] R := by
    letI : ℒₛₑₜ-function₁[V] sInter := sInter.definable
    letI : ℒₛₑₜ-predicate[V] IsFinite := IsFinite.definable
    change ℒₛₑₜ-relation₃[V] (fun T S X ↦
      ∀ U : V, U ∈ T ↔ U ∈ ℘ X ∧ ∃ F : V, F ⊆ S ∧ IsFinite F ∧ IsNonempty F ∧ U = ⋂ˢ F)
    definability
  have hEq : (fun T S X ↦ T = finiteIntersections S X) = R := by
    funext T S X
    exact propext <| by
      constructor
      · intro h U
        simp [h, finiteIntersections]
      · intro h
        ext U
        simpa [finiteIntersections] using h U
  exact hEq ▸ hR

instance finiteIntersections.definable : ℒₛₑₜ-function₂[V] finiteIntersections :=
  finiteIntersections_eq_definable

@[simp] lemma mem_finiteIntersections_iff {S X U : V} :
    U ∈ finiteIntersections S X ↔
      U ⊆ X ∧ ∃ F : V, F ⊆ S ∧ IsFinite F ∧ IsNonempty F ∧ U = ⋂ˢ F := by
  simp [finiteIntersections, mem_power_iff]

namespace IsSubbasisOn

lemma mem_finiteIntersections {S X U : V} (h : IsSubbasisOn S X) (hU : U ∈ S) :
    U ∈ finiteIntersections S X := by
  refine (mem_finiteIntersections_iff (S := S) (X := X) (U := U)).2 ?_
  refine ⟨h.member_subset_space hU, ?_⟩
  refine ⟨{U}, ?_, singleton_isFinite U, inferInstance, ?_⟩
  · intro W hW
    have hWU : W = U := by simpa using hW
    simpa [hWU] using hU
  · exact (sInter_singleton U).symm

lemma finiteIntersections_isBasis [V ⊧ₘ* 𝗭𝗙] {S X : V} (h : IsSubbasisOn S X) :
    IsBasisOn (finiteIntersections S X) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    simpa [mem_power_iff] using (mem_finiteIntersections_iff (S := S) (X := X) (U := U)).mp hU |>.1
  · intro x hx
    rcases h.cover hx with ⟨U, hUS, hxU⟩
    exact ⟨U, h.mem_finiteIntersections hUS, hxU⟩
  · intro U hU W hW x hx
    rcases (mem_finiteIntersections_iff (S := S) (X := X) (U := U)).mp hU with
      ⟨hUX, F, hFS, hFfin, hFne, hUeq⟩
    rcases (mem_finiteIntersections_iff (S := S) (X := X) (U := W)).mp hW with
      ⟨hWX, G, hGS, hGfin, hGne, hWeq⟩
    let H : V := F ∪ G
    have hHS : H ⊆ S := by
      intro Y hYH
      rcases mem_union_iff.mp hYH with (hYF | hYG)
      · exact hFS _ hYF
      · exact hGS _ hYG
    have hHfin : IsFinite H := hFfin.union (V := V) hGfin
    have hHne : IsNonempty H := IsNonempty_union_iff.mpr (Or.inl hFne)
    have hxU : x ∈ U := (mem_inter_iff.mp hx).1
    have hxW : x ∈ W := (mem_inter_iff.mp hx).2
    have hxH : x ∈ ⋂ˢ H := by
      letI : IsNonempty F := hFne
      letI : IsNonempty G := hGne
      letI : IsNonempty H := hHne
      rw [mem_sInter_iff_of_nonempty]
      intro Y hYH
      rcases mem_union_iff.mp hYH with (hYF | hYG)
      · exact (mem_sInter_iff_of_nonempty.mp (by simpa [hUeq] using hxU)) Y hYF
      · exact (mem_sInter_iff_of_nonempty.mp (by simpa [hWeq] using hxW)) Y hYG
    have hsubU : ⋂ˢ H ⊆ U := by
      letI : IsNonempty F := hFne
      letI : IsNonempty H := hHne
      have hsub : ⋂ˢ H ⊆ ⋂ˢ F := by
        refine (subset_sInter_iff_of_nonempty (x := ⋂ˢ H) (y := F)).2 ?_
        intro Y hYF
        exact sInter_subset_of_mem_of_nonempty (x := Y) (y := H)
          (mem_union_iff.mpr (Or.inl hYF))
      simpa [hUeq] using hsub
    have hsubW : ⋂ˢ H ⊆ W := by
      letI : IsNonempty G := hGne
      letI : IsNonempty H := hHne
      have hsub : ⋂ˢ H ⊆ ⋂ˢ G := by
        refine (subset_sInter_iff_of_nonempty (x := ⋂ˢ H) (y := G)).2 ?_
        intro Y hYG
        exact sInter_subset_of_mem_of_nonempty (x := Y) (y := H)
          (mem_union_iff.mpr (Or.inr hYG))
      simpa [hWeq] using hsub
    refine ⟨⋂ˢ H, ?_, hxH, ?_⟩
    · refine (mem_finiteIntersections_iff (S := S) (X := X) (U := ⋂ˢ H)).2 ?_
      exact ⟨subset_trans hsubU hUX, H, hHS, hHfin, hHne, rfl⟩
    · intro z hz
      exact mem_inter_iff.mpr ⟨hsubU z hz, hsubW z hz⟩

end IsSubbasisOn

/-- The topology on `X` generated by the basis `B`. -/
noncomputable def basisTopology (B X : V) : V :=
  {U ∈ ℘ X ; ∀ x : V, x ∈ U → ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U}

def basisTopology.dfn : Semisentence ℒₛₑₜ 3 :=
  f“T B X. ∀ U, U ∈ T ↔ U ∈ !power.dfn X ∧ ∀ x ∈ U, ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U”

instance basisTopology.defined : ℒₛₑₜ-function₂[V] basisTopology via basisTopology.dfn :=
  ⟨fun v ↦ by
    simp [basisTopology.dfn, basisTopology]
    simp only [mem_ext_iff, mem_sep_iff, mem_power_iff]⟩

instance basisTopology.definable : ℒₛₑₜ-function₂[V] basisTopology :=
  basisTopology.defined.to_definable

@[simp] lemma mem_basisTopology_iff {B X U : V} :
    U ∈ basisTopology B X ↔
      U ⊆ X ∧ ∀ x : V, x ∈ U → ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U := by
  simp [basisTopology, mem_power_iff]

namespace IsBasisOn

lemma mem_basisTopology {B X U : V} (h : IsBasisOn B X) (hU : U ∈ B) :
    U ∈ basisTopology B X := by
  refine (mem_basisTopology_iff (B := B) (X := X) (U := U)).2 ?_
  refine ⟨h.member_subset_space hU, ?_⟩
  intro x hx
  exact ⟨U, hU, hx, fun z hz ↦ hz⟩

lemma refines_finite_sInter [V ⊧ₘ* 𝗭𝗙] {B X F x : V} (h : IsBasisOn B X)
    (hFsub : F ⊆ B) (hFfin : IsFinite F) (hFne : IsNonempty F)
    (hx : x ∈ ⋂ˢ F) :
    ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ ⋂ˢ F := by
  rcases hFne with ⟨Y₀, hY₀F⟩
  letI : IsNonempty F := ⟨Y₀, hY₀F⟩
  have hY₀B : Y₀ ∈ B := hFsub Y₀ hY₀F
  have hxY₀ : x ∈ Y₀ := mem_sInter_iff_of_nonempty.mp hx Y₀ hY₀F
  have hxX : x ∈ X :=
    (IsBasisOn.member_subset_space (B := B) (X := X) (U := Y₀) h hY₀B) x hxY₀
  rcases hFfin with ⟨n, hnω, hFn⟩
  rcases CardEQ.exists_bijective (V := V) hFn with ⟨e, he⟩
  let g : V := inverse e
  have hg : Bijective g n F := by
    dsimp [g]
    exact he.symm
  have hgFun : g ∈ F ^ n := hg.mem_function
  let P : V → Prop := fun k ↦
    k ⊆ n →
      ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ ∀ Y : V, Y ∈ image g k → Z ⊆ Y
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-function₂[V] image := image.definable
    change ℒₛₑₜ-predicate[V] (fun k : V ↦
      k ⊆ n →
        ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ ∀ Y : V, Y ∈ image g k → Z ⊆ Y)
    definability
  have hAll : ∀ k : V, k ∈ (ω : V) → P k := by
    refine naturalNumber_induction (V := V) (P := P) hP ?_ ?_
    · intro _h0n
      rcases h.cover x hxX with ⟨Z, hZB, hxZ⟩
      refine ⟨Z, hZB, hxZ, ?_⟩
      intro Y hY
      rcases mem_image_iff.mp hY with ⟨j, hj0, _hjY⟩
      exact False.elim (not_mem_empty hj0)
    · intro k hkω ih hsuccn
      have hksubn : k ⊆ n := by
        intro j hjk
        exact hsuccn j (mem_succ_iff.mpr (Or.inr hjk))
      rcases ih hksubn with ⟨Z, hZB, hxZ, hZsub⟩
      have hkn : k ∈ n := hsuccn k (mem_succ_self k)
      have hgkRange : g ‘ k ∈ range g := SetTheory.value_mem_range hgFun hkn
      have hgkF : g ‘ k ∈ F := by
        simpa [hg.range_eq] using hgkRange
      have hgkB : g ‘ k ∈ B := hFsub _ hgkF
      have hxgk : x ∈ g ‘ k := mem_sInter_iff_of_nonempty.mp hx (g ‘ k) hgkF
      rcases h.inter_refine hZB hgkB (mem_inter_iff.mpr ⟨hxZ, hxgk⟩) with
        ⟨W, hWB, hxW, hWsubInter⟩
      refine ⟨W, hWB, hxW, ?_⟩
      intro Y hY
      rcases mem_image_iff.mp hY with ⟨j, hjsucc, hjY⟩
      rcases mem_succ_iff.mp hjsucc with hjeq | hjk
      · have hYeq : Y = g ‘ k := by
          have hval : g ‘ j = Y := value_eq_of_kpair_mem hgFun hjY
          simpa [hjeq] using hval.symm
        intro y hyW
        rw [hYeq]
        exact (mem_inter_iff.mp (hWsubInter y hyW)).2
      · intro y hyW
        have hyZ : y ∈ Z := (mem_inter_iff.mp (hWsubInter y hyW)).1
        exact hZsub Y (mem_image_iff.mpr ⟨j, hjk, hjY⟩) y hyZ
  rcases hAll n hnω (fun y hy ↦ hy) with ⟨Z, hZB, hxZ, hZsubImage⟩
  have hgImage : image g n = F := by
    apply subset_antisymm
    · intro Y hY
      rcases mem_image_iff.mp hY with ⟨j, _hjn, hjY⟩
      have hYRange : Y ∈ range g := mem_range_iff.mpr ⟨j, hjY⟩
      simpa [hg.range_eq] using hYRange
    · intro Y hYF
      have hYRange : Y ∈ range g := by simpa [hg.range_eq] using hYF
      rcases mem_range_iff.mp hYRange with ⟨j, hjY⟩
      have hjn : j ∈ n := (mem_of_mem_functions hgFun hjY).1
      exact mem_image_iff.mpr ⟨j, hjn, hjY⟩
  refine ⟨Z, hZB, hxZ, ?_⟩
  refine (subset_sInter_iff_of_nonempty (x := Z) (y := F)).2 ?_
  intro Y hYF
  exact hZsubImage Y (by simpa [hgImage] using hYF)

lemma finiteIntersections_refines [V ⊧ₘ* 𝗭𝗙] {B X U x : V}
    (h : IsBasisOn B X) (hU : U ∈ finiteIntersections B X) (hx : x ∈ U) :
    ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U := by
  rcases (mem_finiteIntersections_iff (S := B) (X := X) (U := U)).mp hU with
    ⟨_hUX, F, hFsub, hFfin, hFne, hUeq⟩
  have hxInter : x ∈ ⋂ˢ F := by simpa [hUeq] using hx
  rcases h.refines_finite_sInter hFsub hFfin hFne hxInter with
    ⟨Z, hZB, hxZ, hZsub⟩
  exact ⟨Z, hZB, hxZ, by
    intro y hyZ
    simpa [hUeq] using hZsub y hyZ⟩

lemma basisTopology_isTopology {B X : V} (h : IsBasisOn B X) :
    IsTopologyOn (basisTopology B X) X := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    simpa [mem_power_iff] using (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp hU |>.1
  · refine (mem_basisTopology_iff (B := B) (X := X) (U := ∅)).2 ?_
    refine ⟨empty_subset X, ?_⟩
    intro x hx
    simp at hx
  · refine (mem_basisTopology_iff (B := B) (X := X) (U := X)).2 ?_
    refine ⟨fun x hx ↦ hx, ?_⟩
    intro x hx
    rcases h.cover x hx with ⟨U, hU, hxU⟩
    exact ⟨U, hU, hxU, h.member_subset_space hU⟩
  · intro 𝒰 h𝒰
    have h𝒰sub : 𝒰 ⊆ basisTopology B X := by
      simpa [mem_power_iff] using h𝒰
    refine (mem_basisTopology_iff (B := B) (X := X) (U := ⋃ˢ 𝒰)).2 ?_
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_sUnion_iff.mp hx with ⟨U, hU𝒰, hxU⟩
      exact (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp (h𝒰sub U hU𝒰) |>.1 x hxU
    · intro x hx
      rcases mem_sUnion_iff.mp hx with ⟨U, hU𝒰, hxU⟩
      rcases (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp (h𝒰sub U hU𝒰) |>.2 x hxU with
        ⟨Z, hZB, hxZ, hZU⟩
      refine ⟨Z, hZB, hxZ, ?_⟩
      intro z hz
      exact mem_sUnion_iff.mpr ⟨U, hU𝒰, hZU z hz⟩
  · intro U hU W hW
    rcases (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp hU with ⟨hUX, hUloc⟩
    rcases (mem_basisTopology_iff (B := B) (X := X) (U := W)).mp hW with ⟨hWX, hWloc⟩
    refine (mem_basisTopology_iff (B := B) (X := X) (U := U ∩ W)).2 ?_
    refine ⟨?_, ?_⟩
    · intro x hx
      exact hUX x (mem_inter_iff.mp hx).1
    · intro x hx
      rcases mem_inter_iff.mp hx with ⟨hxU, hxW⟩
      rcases hUloc x hxU with ⟨ZU, hZUB, hxZU, hZUsub⟩
      rcases hWloc x hxW with ⟨ZW, hZWB, hxZW, hZWsub⟩
      rcases h.inter_refine hZUB hZWB (mem_inter_iff.mpr ⟨hxZU, hxZW⟩) with
        ⟨Z, hZB, hxZ, hZsub⟩
      refine ⟨Z, hZB, hxZ, ?_⟩
      intro z hz
      rcases mem_inter_iff.mp (hZsub z hz) with ⟨hzZU, hzZW⟩
      exact mem_inter_iff.mpr ⟨hZUsub z hzZU, hZWsub z hzZW⟩

lemma basisTopology_subset_of_refines {B C X : V}
    (href : ∀ U : V, U ∈ B → ∀ x : V, x ∈ U →
      ∃ Z : V, Z ∈ C ∧ x ∈ Z ∧ Z ⊆ U) :
    basisTopology B X ⊆ basisTopology C X := by
  intro U hU
  rcases (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp hU with
    ⟨hUX, hUloc⟩
  refine (mem_basisTopology_iff (B := C) (X := X) (U := U)).2 ⟨hUX, ?_⟩
  intro x hxU
  rcases hUloc x hxU with ⟨Z, hZB, hxZ, hZU⟩
  rcases href Z hZB x hxZ with ⟨W, hWC, hxW, hWZ⟩
  exact ⟨W, hWC, hxW, subset_trans hWZ hZU⟩

lemma refined_basis {B C X : V} (h : IsBasisOn B X)
    (hCopen : C ⊆ basisTopology B X)
    (href : ∀ U : V, U ∈ B → ∀ x : V, x ∈ U →
      ∃ Z : V, Z ∈ C ∧ x ∈ Z ∧ Z ⊆ U) :
    IsBasisOn C X := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact mem_power_iff.mpr <|
      (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp (hCopen U hU) |>.1
  · intro x hx
    rcases h.cover x hx with ⟨U, hUB, hxU⟩
    rcases href U hUB x hxU with ⟨Z, hZC, hxZ, _⟩
    exact ⟨Z, hZC, hxZ⟩
  · intro U hU W hW x hx
    rcases mem_inter_iff.mp hx with ⟨hxU, hxW⟩
    rcases (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp (hCopen U hU) with
      ⟨_, hUloc⟩
    rcases (mem_basisTopology_iff (B := B) (X := X) (U := W)).mp (hCopen W hW) with
      ⟨_, hWloc⟩
    rcases hUloc x hxU with ⟨BU, hBUB, hxBU, hBUU⟩
    rcases hWloc x hxW with ⟨BW, hBWB, hxBW, hBWW⟩
    rcases h.inter_refine hBUB hBWB (mem_inter_iff.mpr ⟨hxBU, hxBW⟩) with
      ⟨BZ, hBZB, hxBZ, hBZsub⟩
    rcases href BZ hBZB x hxBZ with ⟨CZ, hCZC, hxCZ, hCZBZ⟩
    refine ⟨CZ, hCZC, hxCZ, ?_⟩
    intro y hy
    have hyBZ : y ∈ BZ := hCZBZ y hy
    rcases mem_inter_iff.mp (hBZsub y hyBZ) with ⟨hyBU, hyBW⟩
    exact mem_inter_iff.mpr ⟨hBUU y hyBU, hBWW y hyBW⟩

lemma basisTopology_eq_of_refined_basis {B C X : V}
    (hCopen : C ⊆ basisTopology B X)
    (href : ∀ U : V, U ∈ B → ∀ x : V, x ∈ U →
      ∃ Z : V, Z ∈ C ∧ x ∈ Z ∧ Z ⊆ U) :
    basisTopology C X = basisTopology B X := by
  apply subset_antisymm
  · intro U hU
    rcases (mem_basisTopology_iff (B := C) (X := X) (U := U)).mp hU with
      ⟨hUX, hUloc⟩
    refine (mem_basisTopology_iff (B := B) (X := X) (U := U)).2 ⟨hUX, ?_⟩
    intro x hxU
    rcases hUloc x hxU with ⟨Z, hZC, hxZ, hZU⟩
    rcases (mem_basisTopology_iff (B := B) (X := X) (U := Z)).mp (hCopen Z hZC) with
      ⟨_, hZloc⟩
    rcases hZloc x hxZ with ⟨W, hWB, hxW, hWZ⟩
    exact ⟨W, hWB, hxW, subset_trans hWZ hZU⟩
  · exact basisTopology_subset_of_refines (B := B) (C := C) (X := X) href

end IsBasisOn

namespace IsTopologyOn

lemma isBasisOn {τ X : V} (h : IsTopologyOn τ X) :
    IsBasisOn τ X := by
  refine ⟨h.subset_power, ?_, ?_⟩
  · intro x hx
    exact ⟨X, h.space_mem, hx⟩
  · intro U hU W hW x hx
    exact ⟨U ∩ W, h.inter_mem hU hW, hx, fun y hy ↦ hy⟩

lemma basisTopology_subset {τ X B : V} (h : IsTopologyOn τ X)
    (hBτ : B ⊆ τ) :
    basisTopology B X ⊆ τ := by
  intro U hU
  rcases (mem_basisTopology_iff (B := B) (X := X) (U := U)).mp hU with
    ⟨_hUX, hUloc⟩
  let 𝒰 : V := {Z ∈ B ; Z ⊆ U}
  have h𝒰τ : 𝒰 ⊆ τ := by
    intro Z hZ
    exact hBτ Z (mem_sep_iff.mp hZ).1
  have hUnion : ⋃ˢ 𝒰 = U := by
    ext x
    constructor
    · intro hx
      rcases mem_sUnion_iff.mp hx with ⟨Z, hZ𝒰, hxZ⟩
      exact (mem_sep_iff.mp hZ𝒰).2 x hxZ
    · intro hx
      rcases hUloc x hx with ⟨Z, hZB, hxZ, hZU⟩
      exact mem_sUnion_iff.mpr ⟨Z, mem_sep_iff.mpr ⟨hZB, hZU⟩, hxZ⟩
  simpa [hUnion] using h.sUnion_mem h𝒰τ

lemma sInter_mem_of_finite_nonempty [V ⊧ₘ* 𝗭𝗙] {τ X F : V}
    (h : IsTopologyOn τ X) (hFsub : F ⊆ τ) (hFfin : IsFinite F)
    (hFne : IsNonempty F) :
    ⋂ˢ F ∈ τ := by
  have hFne' : IsNonempty F := hFne
  rcases hFne with ⟨U₀, hU₀F⟩
  letI : IsNonempty F := ⟨U₀, hU₀F⟩
  have hInterSub : ⋂ˢ F ⊆ X := by
    exact subset_trans (sInter_subset_of_mem_of_nonempty (x := U₀) (y := F) hU₀F)
      (h.member_subset_space (hFsub U₀ hU₀F))
  have hBasis : IsBasisOn τ X := h.isBasisOn
  have hInterBasis : ⋂ˢ F ∈ basisTopology τ X := by
    refine (mem_basisTopology_iff (B := τ) (X := X) (U := ⋂ˢ F)).2 ?_
    refine ⟨hInterSub, ?_⟩
    intro x hx
    exact hBasis.refines_finite_sInter hFsub hFfin hFne' hx
  exact (IsTopologyOn.basisTopology_subset (τ := τ) (X := X) (B := τ)
    h (fun U hU ↦ hU)) (⋂ˢ F) hInterBasis

lemma finiteIntersections_subset_of_subset [V ⊧ₘ* 𝗭𝗙] {τ X S : V}
    (h : IsTopologyOn τ X) (hSτ : S ⊆ τ) :
    finiteIntersections S X ⊆ τ := by
  intro U hU
  rcases (mem_finiteIntersections_iff (S := S) (X := X) (U := U)).mp hU with
    ⟨_hUX, F, hFsub, hFfin, hFne, hUeq⟩
  have hFτ : F ⊆ τ := fun Y hY ↦ hSτ Y (hFsub Y hY)
  simpa [hUeq] using h.sInter_mem_of_finite_nonempty hFτ hFfin hFne

end IsTopologyOn

/-- `B` is a basis for the topology carried by the topological space `T`. -/
def IsBasisFor (T B : V) : Prop :=
  IsBasisOn B (Topology.space T) ∧
  Topology.topology T = basisTopology B (Topology.space T)

instance IsBasisFor.definable : ℒₛₑₜ-relation[V] IsBasisFor := by
  change ℒₛₑₜ-relation[V] (fun T B ↦
    IsBasisOn B (Topology.space T) ∧
    Topology.topology T = basisTopology B (Topology.space T))
  definability

namespace IsBasisFor

lemma isBasisOn {T B : V} (h : IsBasisFor T B) :
    IsBasisOn B (Topology.space T) := h.1

lemma topology_eq {T B : V} (h : IsBasisFor T B) :
    Topology.topology T = basisTopology B (Topology.space T) := h.2

lemma mem_topology {T B U : V} (h : IsBasisFor T B) (hU : U ∈ B) :
    U ∈ Topology.topology T := by
  rw [h.topology_eq]
  exact h.isBasisOn.mem_basisTopology hU

lemma exists_subset_of_open {T B U x : V} (h : IsBasisFor T B)
    (hU : U ∈ Topology.topology T) (hx : x ∈ U) :
    ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U := by
  have hU' : U ∈ basisTopology B (Topology.space T) := by
    simpa [h.topology_eq] using hU
  exact (mem_basisTopology_iff (B := B) (X := Topology.space T) (U := U)).mp hU' |>.2 x hx

lemma refined {T B C : V} (h : IsBasisFor T B)
    (hCopen : C ⊆ Topology.topology T)
    (href : ∀ U : V, U ∈ B → ∀ x : V, x ∈ U →
      ∃ Z : V, Z ∈ C ∧ x ∈ Z ∧ Z ⊆ U) :
    IsBasisFor T C := by
  have hCopen' : C ⊆ basisTopology B (Topology.space T) := by
    intro U hU
    simpa [h.topology_eq] using hCopen U hU
  have hEq :
      basisTopology C (Topology.space T) =
        basisTopology B (Topology.space T) :=
    IsBasisOn.basisTopology_eq_of_refined_basis
      (B := B) (C := C) (X := Topology.space T) hCopen' href
  exact ⟨h.isBasisOn.refined_basis hCopen' href, by
    rw [h.topology_eq, hEq]⟩

end IsBasisFor

namespace IsPerfect

lemma exists_disjoint_basis_subsets {T A B U : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsPerfect T A) (hB : IsBasisFor T B)
    (hU : U ∈ Topology.topology T) (hUA : IsNonempty (U ∩ A)) :
    ∃ O₀ P₀ : V,
      O₀ ∈ B ∧ P₀ ∈ B ∧
      O₀ ⊆ U ∧ P₀ ⊆ U ∧
      IsNonempty (O₀ ∩ A) ∧ IsNonempty (P₀ ∩ A) ∧ O₀ ∩ P₀ = ∅ := by
  rcases hA.exists_disjoint_open_subsets hT hHaus hU hUA with
    ⟨O, P, hOopen, hPopen, hOU, hPU, hOA, hPA, hOP⟩
  rcases hOA with ⟨x, hxOA⟩
  rcases mem_inter_iff.mp hxOA with ⟨hxO, hxA⟩
  rcases hPA with ⟨y, hyPA⟩
  rcases mem_inter_iff.mp hyPA with ⟨hyP, hyA⟩
  rcases hB.exists_subset_of_open hOopen hxO with
    ⟨V₀, hV₀B, hxV₀, hV₀O⟩
  rcases hB.exists_subset_of_open hPopen hyP with
    ⟨W₀, hW₀B, hyW₀, hW₀P⟩
  refine ⟨V₀, W₀, hV₀B, hW₀B, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hOU z (hV₀O z hz)
  · intro z hz
    exact hPU z (hW₀P z hz)
  · exact ⟨x, mem_inter_iff.mpr ⟨hxV₀, hxA⟩⟩
  · exact ⟨y, mem_inter_iff.mpr ⟨hyW₀, hyA⟩⟩
  · apply subset_empty_iff_eq_empty.mp
    intro z hz
    rcases mem_inter_iff.mp hz with ⟨hzV, hzW⟩
    have hzOP : z ∈ O ∩ P := by
      exact mem_inter_iff.mpr ⟨hV₀O z hzV, hW₀P z hzW⟩
    rw [hOP] at hzOP
    exact hzOP

end IsPerfect

/-- A topological space is second countable when its topology has a countable
basis. -/
def IsSecondCountable (T : V) : Prop :=
  ∃ B : V, B ≤# (ω : V) ∧ IsBasisFor T B

instance IsSecondCountable.definable : ℒₛₑₜ-predicate[V] IsSecondCountable := by
  letI : ℒₛₑₜ-relation[V] CardLE := CardLE.definable
  change ℒₛₑₜ-predicate[V] (fun T ↦ ∃ B : V, B ≤# (ω : V) ∧ IsBasisFor T B)
  definability

namespace IsSecondCountable

lemma exists_countable_basis {T : V} (h : IsSecondCountable T) :
    ∃ B : V, B ≤# (ω : V) ∧ IsBasisFor T B := h

end IsSecondCountable

section CountableIndex

variable [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isOrdinalPair_of_mem_omega_prod {p : V}
    (hp : p ∈ (ω : V) ×ˢ (ω : V)) :
    IsOrdinalPair p := by
  rcases mem_prod_iff.mp hp with ⟨m, hmω, n, hnω, rfl⟩
  exact IsOrdinalPair.mk (IsOrdinal.of_mem hmω) (IsOrdinal.of_mem hnω)

lemma range_cardLE_omega_of_mem_function_subset_omega_prod
    {f A X : V}
    (hA : A ⊆ (ω : V) ×ˢ (ω : V)) (hf : f ∈ X ^ A) :
    range f ≤# (ω : V) := by
  let Ω2 : V := (ω : V) ×ˢ (ω : V)
  let R : V → V → Prop := fun y p ↦
    p ∈ A ∧ ⟨p, y⟩ₖ ∈ f ∧
      ∀ q : V, q ∈ A → ⟨q, y⟩ₖ ∈ f → q = p ∨ OrdinalPairLT p q
  have hR : ℒₛₑₜ-relation[V] R := by
    letI : ℒₛₑₜ-relation[V] OrdinalPairLT := OrdinalPairLT.definable
    change ℒₛₑₜ-relation[V] (fun y p ↦
      p ∈ A ∧ ⟨p, y⟩ₖ ∈ f ∧
        ∀ q : V, q ∈ A → ⟨q, y⟩ₖ ∈ f → q = p ∨ OrdinalPairLT p q)
    definability
  have hfun : ∀ y : V, y ∈ range f → ∃! p : V, R y p := by
    intro y hyRange
    let F : V := {p ∈ A ; ⟨p, y⟩ₖ ∈ f}
    have hFpair : ∀ p : V, p ∈ F → IsOrdinalPair p := by
      intro p hpF
      exact isOrdinalPair_of_mem_omega_prod (V := V) (hA p ((mem_sep_iff.mp hpF).1))
    have hFne : F ≠ ∅ := by
      rcases mem_range_iff.mp hyRange with ⟨p₀, hp₀y⟩
      have hp₀A : p₀ ∈ A := (mem_of_mem_functions hf hp₀y).1
      exact ne_empty_iff_isNonempty.mpr
        ⟨p₀, mem_sep_iff.mpr ⟨hp₀A, hp₀y⟩⟩
    rcases exists_least_ordinalPairLT_of_ne_empty hFpair hFne with
      ⟨p, hpF, hpLeast⟩
    rcases mem_sep_iff.mp hpF with ⟨hpA, hpy⟩
    refine ⟨p, ⟨hpA, hpy, ?_⟩, ?_⟩
    · intro q hqA hqy
      exact hpLeast q (mem_sep_iff.mpr ⟨hqA, hqy⟩)
    · intro q hqR
      rcases hqR with ⟨hqA, hqy, hqLeast⟩
      rcases hpLeast q (mem_sep_iff.mpr ⟨hqA, hqy⟩) with hqp | hpq
      · exact hqp
      · rcases hqLeast p hpA hpy with hpqEq | hqp'
        · exact hpqEq.symm
        · have hpOrd : IsOrdinalPair p := isOrdinalPair_of_mem_omega_prod (V := V) (hA p hpA)
          have hqOrd : IsOrdinalPair q := isOrdinalPair_of_mem_omega_prod (V := V) (hA q hqA)
          have hpp : OrdinalPairLT p p :=
            ordinalPairLT_trans hpOrd hqOrd hpOrd hpq hqp'
          exact False.elim ((ordinalPairLT_irrefl hpOrd) hpp)
  rcases replacement_graph_exists_on_of_definableRelation (X := range f) R hR hfun with
    ⟨s, hsFunc, hsDom, hsGraph⟩
  letI : IsFunction s := hsFunc
  have hsRangeSub : range s ⊆ Ω2 := by
    intro p hpRange
    rcases mem_range_iff.mp hpRange with ⟨y, hyp⟩
    have hyRange : y ∈ range f := by
      simpa [hsDom] using mem_domain_of_kpair_mem hyp
    exact hA p ((hsGraph y hyRange p).1 hyp).1
  have hsFun : s ∈ Ω2 ^ range f := by
    apply mem_function.intro
    · intro r hr
      rcases show ∃ y ∈ domain s, ∃ p ∈ range s, r = ⟨y, p⟩ₖ from by
          simpa [mem_prod_iff] using
            subset_prod_of_mem_function (IsFunction.mem_function s) _ hr with
        ⟨y, hyDom, p, hpRange, rfl⟩
      have hyRange : y ∈ range f := by simpa [hsDom] using hyDom
      simpa [mem_prod_iff] using And.intro hyRange (hsRangeSub p hpRange)
    · intro y hyRange
      rcases hfun y hyRange with ⟨p, hp, hpuniq⟩
      refine ⟨p, (hsGraph y hyRange p).2 hp, ?_⟩
      intro p' hyp'
      exact hpuniq _ ((hsGraph y hyRange p').1 hyp')
  have hsInj : Injective s := by
    letI : IsFunction f := IsFunction.of_mem hf
    intro y₁ y₂ p hy₁p hy₂p
    have hy₁Range : y₁ ∈ range f := by
      simpa [hsDom] using mem_domain_of_kpair_mem hy₁p
    have hy₂Range : y₂ ∈ range f := by
      simpa [hsDom] using mem_domain_of_kpair_mem hy₂p
    have hR₁ : R y₁ p := (hsGraph y₁ hy₁Range p).1 hy₁p
    have hR₂ : R y₂ p := (hsGraph y₂ hy₂Range p).1 hy₂p
    exact IsFunction.unique hR₁.2.1 hR₂.2.1
  have hRangeLeProd : range f ≤# Ω2 := ⟨s, hsFun, hsInj⟩
  have hProdLeOmega : Ω2 ≤# (ω : V) := by
    dsimp [Ω2]
    exact (prod_cardEQ_self_of_isCardinal_of_ω_subset (V := V)
      (isCardinal_ω (V := V)) (fun x hx ↦ hx)).le
  exact hRangeLeProd.trans hProdLeOmega

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A ZF-safe selector for countable families.  If `e` injects `A` into `ω`,
then every nonempty definable subfamily of `A` has a unique member with
least `e`-code.  This is the basic replacement-friendly substitute for making
countably many arbitrary choices. -/
lemma exists_unique_least_code_of_countable_pred
    {A e : V} {P : V → Prop}
    (he : e ∈ (ω : V) ^ A) (heInj : Injective e)
    (hP : ℒₛₑₜ-predicate[V] P)
    (hEx : ∃ x : V, x ∈ A ∧ P x) :
    ∃! x : V, x ∈ A ∧ P x ∧
      ∀ y : V, y ∈ A → P y → e ‘ x ⊆ e ‘ y := by
  let Q : V → Prop := fun η ↦
    η ∈ (ω : V) ∧ ∃ x : V, x ∈ A ∧ P x ∧ e ‘ x = η
  have hQ : ℒₛₑₜ-predicate[V] Q := by
    letI : ℒₛₑₜ-predicate[V] P := hP
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    dsimp [Q]
    definability
  have hQex : ∃ η : V, IsOrdinal η ∧ Q η := by
    rcases hEx with ⟨x, hxA, hxP⟩
    have hηω : e ‘ x ∈ (ω : V) :=
      range_subset_of_mem_function he _
        (SetTheory.value_mem_range he hxA)
    exact ⟨e ‘ x, IsOrdinal.of_mem hηω, hηω, x, hxA, hxP, rfl⟩
  rcases exists_least_ordinal_of_exists (P := Q) hQ hQex with
    ⟨η, hηOrd, hηQ, hηLeast⟩
  rcases hηQ.2 with ⟨x, hxA, hxP, hxCode⟩
  refine ExistsUnique.intro x ?_ ?_
  · refine ⟨hxA, hxP, ?_⟩
    intro y hyA hyP
    have hyω : e ‘ y ∈ (ω : V) :=
      range_subset_of_mem_function he _
        (SetTheory.value_mem_range he hyA)
    have hyQ : Q (e ‘ y) := ⟨hyω, y, hyA, hyP, rfl⟩
    simpa [hxCode] using
      hηLeast (e ‘ y) (IsOrdinal.of_mem hyω) hyQ
  · intro z hz
    rcases hz with ⟨hzA, hzP, hzLeast⟩
    have hxLeZ : e ‘ x ⊆ e ‘ z := by
      exact (show x ∈ A ∧ P x ∧
          (∀ y : V, y ∈ A → P y → e ‘ x ⊆ e ‘ y) from
        ⟨hxA, hxP, by
          intro y hyA hyP
          have hyω : e ‘ y ∈ (ω : V) :=
            range_subset_of_mem_function he _
              (SetTheory.value_mem_range he hyA)
          have hyQ : Q (e ‘ y) := ⟨hyω, y, hyA, hyP, rfl⟩
          simpa [hxCode] using
            hηLeast (e ‘ y) (IsOrdinal.of_mem hyω) hyQ⟩).2.2 z hzA hzP
    have hzLeX : e ‘ z ⊆ e ‘ x := hzLeast x hxA hxP
    have hCodeEq : e ‘ z = e ‘ x := subset_antisymm hzLeX hxLeZ
    letI : IsFunction e := IsFunction.of_mem he
    have hxDom : x ∈ domain e := by
      simpa [domain_eq_of_mem_function he] using hxA
    have hzDom : z ∈ domain e := by
      simpa [domain_eq_of_mem_function he] using hzA
    have hxPair : ⟨x, e ‘ x⟩ₖ ∈ e :=
      (IsFunction.value_eq_iff_kpair_mem (f := e) (x := x)
        (y := e ‘ x) hxDom).mp rfl
    have hzPair : ⟨z, e ‘ x⟩ₖ ∈ e := by
      have hzPair' : ⟨z, e ‘ z⟩ₖ ∈ e :=
        (IsFunction.value_eq_iff_kpair_mem (f := e) (x := z)
          (y := e ‘ z) hzDom).mp rfl
      simpa [hCodeEq] using hzPair'
    exact heInj z x (e ‘ x) hzPair hxPair

lemma ordinalPairInitialSegmentType_mem_omega_of_mem_omega_prod
    {p : V} (hp : p ∈ (ω : V) ×ˢ (ω : V)) :
    ordinalPairInitialSegmentType p ∈ (ω : V) := by
  have htarget : IsOrdinalPair ⟨0, (ω : V)⟩ₖ :=
    IsOrdinalPair.mk (by infer_instance) (by infer_instance)
  have hpSeg : p ∈ ordinalPairInitialSegment ⟨0, (ω : V)⟩ₖ := by
    simpa [ordinalPairInitialSegment_zero_fst_eq_prod
      (α := (ω : V)) (by infer_instance)] using hp
  have hpLT : OrdinalPairLT p ⟨0, (ω : V)⟩ₖ :=
    (mem_ordinalPairInitialSegment_iff_of_isOrdinalPair htarget).1 hpSeg
  have htype :
      ordinalPairInitialSegmentType p ∈ ordinalPairZeroFstType (ω : V) := by
    simpa [ordinalPairZeroFstType] using
      ordinalPairInitialSegmentType_strictIncreasing (V := V) hpLT
  simpa [ordinalPairZeroFstType_ω (V := V)] using htype

lemma ordinalPairInitialSegmentType_injective_of_isOrdinalPair
    {p q : V} (hp : IsOrdinalPair p) (hq : IsOrdinalPair q)
    (h : ordinalPairInitialSegmentType p = ordinalPairInitialSegmentType q) :
    p = q := by
  rcases ordinalPairLT_trichotomy hp hq with hpq | hpq | hqp
  · have hlt :
        ordinalPairInitialSegmentType p ∈ ordinalPairInitialSegmentType q :=
      ordinalPairInitialSegmentType_strictIncreasing (V := V) hpq
    rw [h] at hlt
    exact False.elim ((mem_irrefl (ordinalPairInitialSegmentType q)) hlt)
  · exact hpq
  · have hlt :
        ordinalPairInitialSegmentType q ∈ ordinalPairInitialSegmentType p :=
      ordinalPairInitialSegmentType_strictIncreasing (V := V) hqp
    rw [h] at hlt
    exact False.elim ((mem_irrefl (ordinalPairInitialSegmentType q)) hlt)

/-- A definable injection `ω × ω → ω`, represented by the ordinal-pair rank. -/
noncomputable def omegaPairCode (a b : V) : V :=
  ordinalPairInitialSegmentType ⟨a, b⟩ₖ

instance omegaPairCode.definable :
    ℒₛₑₜ-function₂[V] omegaPairCode := by
  change ℒₛₑₜ-function₂[V] (fun a b ↦ ordinalPairInitialSegmentType ⟨a, b⟩ₖ)
  definability

lemma omegaPairCode_mem_omega {a b : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    omegaPairCode a b ∈ (ω : V) := by
  exact ordinalPairInitialSegmentType_mem_omega_of_mem_omega_prod (V := V)
    (by simpa [omegaPairCode, mem_prod_iff] using And.intro ha hb)

lemma omegaPairCode_injective {a b c d : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V))
    (hc : c ∈ (ω : V)) (hd : d ∈ (ω : V))
    (h : omegaPairCode a b = omegaPairCode c d) :
    a = c ∧ b = d := by
  have hp : IsOrdinalPair ⟨a, b⟩ₖ :=
    IsOrdinalPair.mk (IsOrdinal.of_mem ha) (IsOrdinal.of_mem hb)
  have hq : IsOrdinalPair ⟨c, d⟩ₖ :=
    IsOrdinalPair.mk (IsOrdinal.of_mem hc) (IsOrdinal.of_mem hd)
  have hpq :
      (⟨a, b⟩ₖ : V) = ⟨c, d⟩ₖ :=
    ordinalPairInitialSegmentType_injective_of_isOrdinalPair
      (V := V) hp hq (by simpa [omegaPairCode] using h)
  exact kpair_inj hpq

/-- Code a pair from two countably coded sets by first applying the two
component codes and then the fixed injection `ω × ω → ω`. -/
noncomputable def countableProductCode (eA eB p : V) : V :=
  omegaPairCode (eA ‘ (kpair.π₁ p)) (eB ‘ (kpair.π₂ p))

instance countableProductCode.definable :
    ℒₛₑₜ-function₃[V] countableProductCode := by
  change ℒₛₑₜ-function₃[V] (fun eA eB p ↦
    omegaPairCode (eA ‘ (kpair.π₁ p)) (eB ‘ (kpair.π₂ p)))
  definability

lemma countableProductCode_mem_omega {A B eA eB p : V}
    (heA : eA ∈ (ω : V) ^ A) (heB : eB ∈ (ω : V) ^ B)
    (hp : p ∈ A ×ˢ B) :
    countableProductCode eA eB p ∈ (ω : V) := by
  rcases mem_prod_iff.mp hp with ⟨a, haA, b, hbB, rfl⟩
  simpa [countableProductCode] using omegaPairCode_mem_omega (V := V)
    (range_subset_of_mem_function heA _
      (SetTheory.value_mem_range heA haA))
    (range_subset_of_mem_function heB _
      (SetTheory.value_mem_range heB hbB))

lemma countableProductCode_injective_on_product {A B eA eB p q : V}
    (heA : eA ∈ (ω : V) ^ A) (heAInj : Injective eA)
    (heB : eB ∈ (ω : V) ^ B) (heBInj : Injective eB)
    (hp : p ∈ A ×ˢ B) (hq : q ∈ A ×ˢ B)
    (hcode : countableProductCode eA eB p =
      countableProductCode eA eB q) :
    p = q := by
  rcases mem_prod_iff.mp hp with ⟨a, haA, b, hbB, hpEq⟩
  rcases mem_prod_iff.mp hq with ⟨c, hcA, d, hdB, hqEq⟩
  subst hpEq
  subst hqEq
  have hea : eA ‘ a ∈ (ω : V) :=
    range_subset_of_mem_function heA _
      (SetTheory.value_mem_range heA haA)
  have heb : eB ‘ b ∈ (ω : V) :=
    range_subset_of_mem_function heB _
      (SetTheory.value_mem_range heB hbB)
  have hec : eA ‘ c ∈ (ω : V) :=
    range_subset_of_mem_function heA _
      (SetTheory.value_mem_range heA hcA)
  have hed : eB ‘ d ∈ (ω : V) :=
    range_subset_of_mem_function heB _
      (SetTheory.value_mem_range heB hdB)
  rcases omegaPairCode_injective (V := V) hea heb hec hed
      (by simpa [countableProductCode] using hcode) with
    ⟨hacCode, hbdCode⟩
  letI : IsFunction eA := IsFunction.of_mem heA
  letI : IsFunction eB := IsFunction.of_mem heB
  have haDom : a ∈ domain eA := by
    simpa [domain_eq_of_mem_function heA] using haA
  have hcDom : c ∈ domain eA := by
    simpa [domain_eq_of_mem_function heA] using hcA
  have hbDom : b ∈ domain eB := by
    simpa [domain_eq_of_mem_function heB] using hbB
  have hdDom : d ∈ domain eB := by
    simpa [domain_eq_of_mem_function heB] using hdB
  have haPair : ⟨a, eA ‘ a⟩ₖ ∈ eA :=
    (IsFunction.value_eq_iff_kpair_mem (f := eA) (x := a)
      (y := eA ‘ a) haDom).mp rfl
  have hcPair : ⟨c, eA ‘ a⟩ₖ ∈ eA := by
    have hcPair' : ⟨c, eA ‘ c⟩ₖ ∈ eA :=
      (IsFunction.value_eq_iff_kpair_mem (f := eA) (x := c)
        (y := eA ‘ c) hcDom).mp rfl
    simpa [hacCode] using hcPair'
  have hbPair : ⟨b, eB ‘ b⟩ₖ ∈ eB :=
    (IsFunction.value_eq_iff_kpair_mem (f := eB) (x := b)
      (y := eB ‘ b) hbDom).mp rfl
  have hdPair : ⟨d, eB ‘ b⟩ₖ ∈ eB := by
    have hdPair' : ⟨d, eB ‘ d⟩ₖ ∈ eB :=
      (IsFunction.value_eq_iff_kpair_mem (f := eB) (x := d)
        (y := eB ‘ d) hdDom).mp rfl
    simpa [hbdCode] using hdPair'
  have hac : a = c := heAInj a c (eA ‘ a) haPair hcPair
  have hbd : b = d := heBInj b d (eB ‘ b) hbPair hdPair
  simp [hac, hbd]

lemma countableProduct_cardLE_omega_of_codes {A B eA eB : V}
    (heA : eA ∈ (ω : V) ^ A) (heAInj : Injective eA)
    (heB : eB ∈ (ω : V) ^ B) (heBInj : Injective eB) :
    (A ×ˢ B) ≤# (ω : V) := by
  let F : V → V := fun p ↦ countableProductCode eA eB p
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun p ↦ countableProductCode eA eB p)
    definability
  have hFmem : ∀ p : V, p ∈ A ×ˢ B → F p ∈ (ω : V) := by
    intro p hp
    exact countableProductCode_mem_omega (V := V) heA heB hp
  rcases graph_exists_mem_function_of_definableFunction
      (A ×ˢ B) (ω : V) F hFdef hFmem with
    ⟨f, hf, hfGraph⟩
  refine ⟨f, hf, ?_⟩
  intro p q η hpη hqη
  have hp : p ∈ A ×ˢ B := (mem_of_mem_functions hf hpη).1
  have hq : q ∈ A ×ˢ B := (mem_of_mem_functions hf hqη).1
  have hηp : η = F p := (hfGraph p hp η).1 hpη
  have hηq : η = F q := (hfGraph q hq η).1 hqη
  exact countableProductCode_injective_on_product (V := V)
    heA heAInj heB heBInj hp hq (by simpa [F] using hηp.symm.trans hηq)

lemma prod_cardLE_omega_of_cardLE_omega {A B : V}
    (hA : A ≤# (ω : V)) (hB : B ≤# (ω : V)) :
    (A ×ˢ B) ≤# (ω : V) := by
  rcases hA with ⟨eA, heA, heAInj⟩
  rcases hB with ⟨eB, heB, heBInj⟩
  exact countableProduct_cardLE_omega_of_codes (V := V)
    heA heAInj heB heBInj

lemma exists_unique_least_product_code_of_countable_pred
    {A B eA eB : V} {R : V → V → Prop}
    (heA : eA ∈ (ω : V) ^ A) (heAInj : Injective eA)
    (heB : eB ∈ (ω : V) ^ B) (heBInj : Injective eB)
    (hR : ℒₛₑₜ-relation[V] R)
    (hEx : ∃ a : V, a ∈ A ∧ ∃ b : V, b ∈ B ∧ R a b) :
    ∃! p : V, p ∈ A ×ˢ B ∧ R (kpair.π₁ p) (kpair.π₂ p) ∧
      ∀ q : V, q ∈ A ×ˢ B → R (kpair.π₁ q) (kpair.π₂ q) →
        countableProductCode eA eB p ⊆ countableProductCode eA eB q := by
  let F : V → V := fun p ↦ countableProductCode eA eB p
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun p ↦ countableProductCode eA eB p)
    definability
  have hFmem : ∀ p : V, p ∈ A ×ˢ B → F p ∈ (ω : V) := by
    intro p hp
    exact countableProductCode_mem_omega (V := V) heA heB hp
  rcases graph_exists_mem_function_of_definableFunction
      (A ×ˢ B) (ω : V) F hFdef hFmem with
    ⟨f, hf, hfGraph⟩
  have hfInj : Injective f := by
    intro p q η hpη hqη
    have hp : p ∈ A ×ˢ B := (mem_of_mem_functions hf hpη).1
    have hq : q ∈ A ×ˢ B := (mem_of_mem_functions hf hqη).1
    have hηp : η = F p := (hfGraph p hp η).1 hpη
    have hηq : η = F q := (hfGraph q hq η).1 hqη
    exact countableProductCode_injective_on_product (V := V)
      heA heAInj heB heBInj hp hq (by simpa [F] using hηp.symm.trans hηq)
  let P : V → Prop := fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-relation[V] R := hR
    change ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p))
    definability
  have hPex : ∃ p : V, p ∈ A ×ˢ B ∧ P p := by
    rcases hEx with ⟨a, haA, b, hbB, hRab⟩
    exact ⟨⟨a, b⟩ₖ, mem_prod_iff.mpr ⟨a, haA, b, hbB, rfl⟩, by
      simpa [P] using hRab⟩
  rcases exists_unique_least_code_of_countable_pred
      (V := V) (A := A ×ˢ B) (e := f) (P := P)
      hf hfInj hP hPex with
    ⟨p, hpLeast, hpUnique⟩
  letI : IsFunction f := IsFunction.of_mem hf
  have hVal : ∀ r : V, r ∈ A ×ˢ B → f ‘ r = F r := by
    intro r hr
    have hrDom : r ∈ domain f := by
      simpa [domain_eq_of_mem_function hf] using hr
    have hpair : ⟨r, f ‘ r⟩ₖ ∈ f :=
      (IsFunction.value_eq_iff_kpair_mem (f := f) (x := r)
        (y := f ‘ r) hrDom).mp rfl
    exact (hfGraph r hr (f ‘ r)).1 hpair
  refine ExistsUnique.intro p ?_ ?_
  · refine ⟨hpLeast.1, hpLeast.2.1, ?_⟩
    intro q hq hqR
    have hqP : P q := by simpa [P] using hqR
    simpa [F, hVal p hpLeast.1, hVal q hq] using
      hpLeast.2.2 q hq hqP
  · intro q hqLeast
    rcases hqLeast with ⟨hq, hqR, hqLeast⟩
    apply hpUnique q
    refine ⟨hq, by simpa [P] using hqR, ?_⟩
    intro r hr hrP
    have hrR : R (kpair.π₁ r) (kpair.π₂ r) := by simpa [P] using hrP
    simpa [F, hVal q hq, hVal r hr] using hqLeast r hr hrR

lemma exists_unique_least_disjoint_basis_pair
    {T A B e U : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsPerfect T A) (hB : IsBasisFor T B)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hU : U ∈ Topology.topology T) (hUA : IsNonempty (U ∩ A)) :
    ∃! p : V, p ∈ B ×ˢ B ∧
      (kpair.π₁ p ⊆ U ∧ kpair.π₂ p ⊆ U ∧
        IsNonempty (kpair.π₁ p ∩ A) ∧
        IsNonempty (kpair.π₂ p ∩ A) ∧
        kpair.π₁ p ∩ kpair.π₂ p = ∅) ∧
      ∀ q : V, q ∈ B ×ˢ B →
        (kpair.π₁ q ⊆ U ∧ kpair.π₂ q ⊆ U ∧
          IsNonempty (kpair.π₁ q ∩ A) ∧
          IsNonempty (kpair.π₂ q ∩ A) ∧
          kpair.π₁ q ∩ kpair.π₂ q = ∅) →
        countableProductCode e e p ⊆ countableProductCode e e q := by
  let R : V → V → Prop := fun V₀ W₀ ↦
    V₀ ⊆ U ∧ W₀ ⊆ U ∧ IsNonempty (V₀ ∩ A) ∧
      IsNonempty (W₀ ∩ A) ∧ V₀ ∩ W₀ = ∅
  have hR : ℒₛₑₜ-relation[V] R := by
    change ℒₛₑₜ-relation[V] (fun V₀ W₀ ↦
      V₀ ⊆ U ∧ W₀ ⊆ U ∧ IsNonempty (V₀ ∩ A) ∧
        IsNonempty (W₀ ∩ A) ∧ V₀ ∩ W₀ = ∅)
    definability
  have hEx : ∃ V₀ : V, V₀ ∈ B ∧ ∃ W₀ : V, W₀ ∈ B ∧ R V₀ W₀ := by
    rcases hA.exists_disjoint_basis_subsets hT hHaus hB hU hUA with
      ⟨V₀, W₀, hV₀B, hW₀B, hV₀U, hW₀U, hV₀A, hW₀A, hVW⟩
    exact ⟨V₀, hV₀B, W₀, hW₀B, hV₀U, hW₀U, hV₀A, hW₀A, hVW⟩
  simpa [R] using
    exists_unique_least_product_code_of_countable_pred
      (V := V) (A := B) (B := B) (eA := e) (eB := e) (R := R)
      he heInj he heInj hR hEx

/-- A pair of basis elements which splits `U` into two disjoint pieces, both
meeting the perfect set `A`. -/
def IsDisjointBasisPairBelow (A B U p : V) : Prop :=
  p ∈ B ×ˢ B ∧
    kpair.π₁ p ⊆ U ∧ kpair.π₂ p ⊆ U ∧
    IsNonempty (kpair.π₁ p ∩ A) ∧
    IsNonempty (kpair.π₂ p ∩ A) ∧
    kpair.π₁ p ∩ kpair.π₂ p = ∅

instance IsDisjointBasisPairBelow.definable :
    ℒₛₑₜ-relation₄[V] IsDisjointBasisPairBelow := by
  change ℒₛₑₜ-relation₄[V] (fun A B U p ↦
    p ∈ B ×ˢ B ∧
      kpair.π₁ p ⊆ U ∧ kpair.π₂ p ⊆ U ∧
      IsNonempty (kpair.π₁ p ∩ A) ∧
      IsNonempty (kpair.π₂ p ∩ A) ∧
      kpair.π₁ p ∩ kpair.π₂ p = ∅)
  definability

/-- A splitting pair whose code is least among all splitting pairs below the
same open set. -/
def IsLeastDisjointBasisPair (A B e U p : V) : Prop :=
  IsDisjointBasisPairBelow A B U p ∧
    ∀ q : V, IsDisjointBasisPairBelow A B U q →
      countableProductCode e e p ⊆ countableProductCode e e q

instance IsLeastDisjointBasisPair.definable :
    ℒₛₑₜ-relation₅[V] IsLeastDisjointBasisPair := by
  letI : ℒₛₑₜ-relation₄[V] IsDisjointBasisPairBelow :=
    IsDisjointBasisPairBelow.definable
  change ℒₛₑₜ-relation₅[V] (fun A B e U p ↦
    IsDisjointBasisPairBelow A B U p ∧
      ∀ q : V, IsDisjointBasisPairBelow A B U q →
        countableProductCode e e p ⊆ countableProductCode e e q)
  definability

/-- The canonical splitting relation is single-valued and total on open sets
meeting `A`.  This relational form is the one used by Replacement in the
binary-tree recursion, so no family of choices is needed. -/
lemma existsUnique_isLeastDisjointBasisPair
    {T A B e U : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsPerfect T A) (hB : IsBasisFor T B)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hU : U ∈ Topology.topology T) (hUA : IsNonempty (U ∩ A)) :
    ∃! p : V, IsLeastDisjointBasisPair A B e U p := by
  rcases exists_unique_least_disjoint_basis_pair
      (V := V) hT hHaus hA hB he heInj hU hUA with
    ⟨p, hp, hpUnique⟩
  refine ExistsUnique.intro p ?_ ?_
  · refine ⟨⟨hp.1, hp.2.1⟩, ?_⟩
    intro q hq
    exact hp.2.2 q hq.1 hq.2
  · intro p' hp'
    apply hpUnique p'
    exact ⟨hp'.1.1, hp'.1.2, fun q hqBB hqValid ↦ hp'.2 q ⟨hqBB, hqValid⟩⟩

/-- Replacement assembles all canonical splitting pairs for a set of open
neighborhoods at once. The index set need not be countable: uniqueness, rather
than any choice principle, supplies the set-theoretic function. -/
lemma exists_leastDisjointBasisPair_function
    {T A B e D : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsPerfect T A) (hB : IsBasisFor T B)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hD : ∀ U ∈ D, U ∈ Topology.topology T ∧ IsNonempty (U ∩ A)) :
    ∃ f : V, f ∈ (B ×ˢ B) ^ D ∧
      ∀ U ∈ D, IsLeastDisjointBasisPair A B e U (f ‘ U) := by
  let R : V → V → Prop := fun U p ↦ IsLeastDisjointBasisPair A B e U p
  have hR : ℒₛₑₜ-relation[V] R := by
    letI : ℒₛₑₜ-relation₅[V] IsLeastDisjointBasisPair :=
      IsLeastDisjointBasisPair.definable
    change ℒₛₑₜ-relation[V] (fun U p ↦ IsLeastDisjointBasisPair A B e U p)
    definability
  have hfun : ∀ U ∈ D, ∃! p : V, R U p := by
    intro U hUD
    exact existsUnique_isLeastDisjointBasisPair
      hT hHaus hA hB he heInj (hD U hUD).1 (hD U hUD).2
  rcases replacement_graph_exists_on_of_definableRelation D R hR hfun with
    ⟨f, hf, hfDom, hfGraph⟩
  letI : IsFunction f := hf
  have hval : ∀ U ∈ D, IsLeastDisjointBasisPair A B e U (f ‘ U) := by
    intro U hUD
    have hUDom : U ∈ domain f := by simpa [hfDom] using hUD
    exact (hfGraph U hUD (f ‘ U)).1
      ((IsFunction.value_eq_iff_kpair_mem hUDom).mp rfl)
  refine ⟨f, ?_, hval⟩
  apply mem_function.intro
  · intro r hr
    have hrProd := subset_prod_of_mem_function (IsFunction.mem_function f) r hr
    rcases mem_prod_iff.mp hrProd with ⟨U, hUDom, p, _hpRange, rfl⟩
    have hUD : U ∈ D := by simpa [hfDom] using hUDom
    have hp : R U p := (hfGraph U hUD p).1 hr
    exact mem_prod_iff.mpr ⟨U, hUD, p, hp.1.1, rfl⟩
  · intro U hUD
    rcases hfun U hUD with ⟨p, hp, hpUnique⟩
    refine ⟨p, (hfGraph U hUD p).2 hp, ?_⟩
    intro q hq
    exact hpUnique q ((hfGraph U hUD q).1 hq)

/-- Each child remains an open neighborhood meeting `A`, so the splitting
operation can be iterated. Siblings are disjoint and lie in their parent. -/
lemma IsLeastDisjointBasisPair.children
    {T A B e U p : V} (hp : IsLeastDisjointBasisPair A B e U p)
    (hB : IsBasisFor T B) :
    (kpair.π₁ p ∈ Topology.topology T ∧ IsNonempty (kpair.π₁ p ∩ A)) ∧
    (kpair.π₂ p ∈ Topology.topology T ∧ IsNonempty (kpair.π₂ p ∩ A)) ∧
    kpair.π₁ p ⊆ U ∧ kpair.π₂ p ⊆ U ∧ kpair.π₁ p ∩ kpair.π₂ p = ∅ := by
  rcases hp.1 with ⟨hpBB, hpU, hqU, hpA, hqA, hpq⟩
  rcases mem_prod_iff.mp hpBB with ⟨P, hPB, Q, hQB, rfl⟩
  refine ⟨⟨?_, hpA⟩, ⟨?_, hqA⟩, hpU, hqU, hpq⟩
  · simpa using hB.mem_topology hPB
  · simpa using hB.mem_topology hQB

lemma omega_prod_cardLE_omega :
    ((ω : V) ×ˢ (ω : V)) ≤# (ω : V) := by
  let F : V → V := fun p ↦ ordinalPairInitialSegmentType p
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun p ↦ ordinalPairInitialSegmentType p)
    definability
  have hFmem : ∀ p ∈ (ω : V) ×ˢ (ω : V), F p ∈ (ω : V) := by
    intro p hp
    exact ordinalPairInitialSegmentType_mem_omega_of_mem_omega_prod (V := V) hp
  rcases graph_exists_mem_function_of_definableFunction
      ((ω : V) ×ˢ (ω : V)) (ω : V) F hFdef hFmem with
    ⟨f, hf, hfGraph⟩
  refine ⟨f, hf, ?_⟩
  intro p q y hpy hqy
  have hp : p ∈ (ω : V) ×ˢ (ω : V) := (mem_of_mem_functions hf hpy).1
  have hq : q ∈ (ω : V) ×ˢ (ω : V) := (mem_of_mem_functions hf hqy).1
  have hyFp : y = F p := (hfGraph p hp y).1 hpy
  have hyFq : y = F q := (hfGraph q hq y).1 hqy
  exact ordinalPairInitialSegmentType_injective_of_isOrdinalPair (V := V)
    (isOrdinalPair_of_mem_omega_prod (V := V) hp)
    (isOrdinalPair_of_mem_omega_prod (V := V) hq)
    (hyFp.symm.trans hyFq)

/-- Successor step for coding finite `ω`-sequences.  The recursion state is
`⟨n, code of the prefix of length n⟩`; the next value folds in `c n`. -/
noncomputable def finiteSequenceCodeStep (c s : V) : V :=
  ⟨succ (kpair.π₁ s), omegaPairCode (kpair.π₂ s) (c ‘ (kpair.π₁ s))⟩ₖ

instance finiteSequenceCodeStep.definable :
    ℒₛₑₜ-function₂[V] finiteSequenceCodeStep := by
  change ℒₛₑₜ-function₂[V] (fun c s ↦
    ⟨succ (kpair.π₁ s), omegaPairCode (kpair.π₂ s) (c ‘ (kpair.π₁ s))⟩ₖ)
  definability

/-- Recursion state used to code a finite sequence. -/
noncomputable def finiteSequenceCodeState (c n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ⟨(0 : V), (0 : V)⟩ₖ
      (finiteSequenceCodeStep c)) n

instance finiteSequenceCodeState.definable :
    ℒₛₑₜ-function₂[V] finiteSequenceCodeState := by
  let Φ : V → V → V := fun c r ↦
    IsOrdinal.SuccLimitRecursionStep ⟨(0 : V), (0 : V)⟩ₖ
      (finiteSequenceCodeStep c) r
  have hΦ : ℒₛₑₜ-function₂[V] Φ := by
    exact IsOrdinal.succLimitRecursionStep_definable_varF
      ⟨(0 : V), (0 : V)⟩ₖ finiteSequenceCodeStep
      finiteSequenceCodeStep.definable
  simpa [finiteSequenceCodeState, IsOrdinal.transfiniteRecursionValueFnVar, Φ] using
    (IsOrdinal.transfiniteRecursionValueFnVar_definable (Φ := Φ) hΦ)

/-- Code of a finite sequence `c : n → ω`, obtained from the second component of
the recursion state. -/
noncomputable def finiteSequenceCode (c n : V) : V :=
  kpair.π₂ (finiteSequenceCodeState c n)

instance finiteSequenceCode.definable :
    ℒₛₑₜ-function₂[V] finiteSequenceCode := by
  change ℒₛₑₜ-function₂[V] (fun c n ↦ kpair.π₂ (finiteSequenceCodeState c n))
  definability

lemma finiteSequenceCodeState_zero (c : V) :
    finiteSequenceCodeState c (0 : V) = ⟨(0 : V), (0 : V)⟩ₖ := by
  unfold finiteSequenceCodeState
  exact IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    ⟨(0 : V), (0 : V)⟩ₖ (finiteSequenceCodeStep c)
    (by definability)

lemma finiteSequenceCodeState_succ (c n : V) (hn : IsOrdinal n) :
    finiteSequenceCodeState c (succ n) =
      finiteSequenceCodeStep c (finiteSequenceCodeState c n) := by
  unfold finiteSequenceCodeState
  exact IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    ⟨(0 : V), (0 : V)⟩ₖ (finiteSequenceCodeStep c)
    (by definability)
    hn

lemma finiteSequenceCodeState_fst_of_mem_omega {c n : V}
    (hn : n ∈ (ω : V)) :
    kpair.π₁ (finiteSequenceCodeState c n) = n := by
  let P : V → Prop := fun n ↦ kpair.π₁ (finiteSequenceCodeState c n) = n
  have hP : ℒₛₑₜ-predicate[V] P := by
    change ℒₛₑₜ-predicate[V] (fun n ↦ kpair.π₁ (finiteSequenceCodeState c n) = n)
    definability
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · simp [P, finiteSequenceCodeState_zero]
    · intro n hn ih
      have hnOrd : IsOrdinal n := IsOrdinal.nat hn
      simp [P, finiteSequenceCodeState_succ c n hnOrd,
        finiteSequenceCodeStep, ih]
  exact hAll n hn

@[simp] lemma finiteSequenceCode_zero (c : V) :
    finiteSequenceCode c (0 : V) = (0 : V) := by
  simp [finiteSequenceCode, finiteSequenceCodeState_zero]

lemma finiteSequenceCode_succ {c n : V} (hn : n ∈ (ω : V)) :
    finiteSequenceCode c (succ n) =
      omegaPairCode (finiteSequenceCode c n) (c ‘ n) := by
  have hnOrd : IsOrdinal n := IsOrdinal.nat hn
  simp [finiteSequenceCode, finiteSequenceCodeState_succ c n hnOrd,
    finiteSequenceCodeStep, finiteSequenceCodeState_fst_of_mem_omega (c := c) hn]

lemma finiteSequenceCode_mem_omega_of_values {c n : V}
    (hn : n ∈ (ω : V))
    (hc : ∀ i : V, i ∈ n → c ‘ i ∈ (ω : V)) :
    finiteSequenceCode c n ∈ (ω : V) := by
  let P : V → Prop := fun n ↦
    ∀ c : V, (∀ i : V, i ∈ n → c ‘ i ∈ (ω : V)) →
      finiteSequenceCode c n ∈ (ω : V)
  have hP : ℒₛₑₜ-predicate[V] P := by
    change ℒₛₑₜ-predicate[V] (fun n ↦
      ∀ c : V, (∀ i : V, i ∈ n → c ‘ i ∈ (ω : V)) →
        finiteSequenceCode c n ∈ (ω : V))
    definability
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · intro c _hc
      simp
    · intro n hn ih c hc
      rw [finiteSequenceCode_succ (c := c) hn]
      refine omegaPairCode_mem_omega (V := V) ?_ ?_
      · exact ih c (fun i hi ↦ hc i (mem_succ_iff.mpr (Or.inr hi)))
      · exact hc n (mem_succ_self n)
  exact hAll n hn c hc

lemma finiteSequenceCode_mem_omega_of_mem_function {c n : V}
    (hn : n ∈ (ω : V)) (hc : c ∈ (ω : V) ^ n) :
    finiteSequenceCode c n ∈ (ω : V) := by
  exact finiteSequenceCode_mem_omega_of_values (V := V) hn
    (fun i hi ↦ range_subset_of_mem_function hc _
      (SetTheory.value_mem_range hc hi))

lemma finiteSequenceCode_values_eq_of_eq {c d n : V}
    (hn : n ∈ (ω : V))
    (hc : ∀ i : V, i ∈ n → c ‘ i ∈ (ω : V))
    (hd : ∀ i : V, i ∈ n → d ‘ i ∈ (ω : V))
    (hcode : finiteSequenceCode c n = finiteSequenceCode d n) :
    ∀ i : V, i ∈ n → c ‘ i = d ‘ i := by
  let P : V → Prop := fun n ↦
    ∀ c d : V,
      (∀ i : V, i ∈ n → c ‘ i ∈ (ω : V)) →
      (∀ i : V, i ∈ n → d ‘ i ∈ (ω : V)) →
      finiteSequenceCode c n = finiteSequenceCode d n →
      ∀ i : V, i ∈ n → c ‘ i = d ‘ i
  have hP : ℒₛₑₜ-predicate[V] P := by
    change ℒₛₑₜ-predicate[V] (fun n ↦
      ∀ c d : V,
        (∀ i : V, i ∈ n → c ‘ i ∈ (ω : V)) →
        (∀ i : V, i ∈ n → d ‘ i ∈ (ω : V)) →
        finiteSequenceCode c n = finiteSequenceCode d n →
        ∀ i : V, i ∈ n → c ‘ i = d ‘ i)
    definability
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · intro c d hc hd hcode i hi
      have hiEmpty : i ∈ (∅ : V) := by
        simp [zero_def] at hi
      exact False.elim (not_mem_empty hiEmpty)
    · intro n hn ih c d hc hd hcode i hi
      have hprevC : finiteSequenceCode c n ∈ (ω : V) :=
        finiteSequenceCode_mem_omega_of_values (V := V) hn
          (fun j hj ↦ hc j (mem_succ_iff.mpr (Or.inr hj)))
      have hprevD : finiteSequenceCode d n ∈ (ω : V) :=
        finiteSequenceCode_mem_omega_of_values (V := V) hn
          (fun j hj ↦ hd j (mem_succ_iff.mpr (Or.inr hj)))
      have hcn : c ‘ n ∈ (ω : V) := hc n (mem_succ_self n)
      have hdn : d ‘ n ∈ (ω : V) := hd n (mem_succ_self n)
      have hpair :
          omegaPairCode (finiteSequenceCode c n) (c ‘ n) =
            omegaPairCode (finiteSequenceCode d n) (d ‘ n) := by
        simpa [finiteSequenceCode_succ (c := c) hn,
          finiteSequenceCode_succ (c := d) hn] using hcode
      have hparts := omegaPairCode_injective (V := V)
        hprevC hcn hprevD hdn hpair
      rcases mem_succ_iff.mp hi with hEq | hiN
      · subst hEq
        exact hparts.2
      · exact ih c d
          (fun j hj ↦ hc j (mem_succ_iff.mpr (Or.inr hj)))
          (fun j hj ↦ hd j (mem_succ_iff.mpr (Or.inr hj)))
          hparts.1 i hiN
  exact hAll n hn c d hc hd hcode

lemma finiteSequenceCode_injective_on_functions {c d n : V}
    (hn : n ∈ (ω : V))
    (hc : c ∈ (ω : V) ^ n) (hd : d ∈ (ω : V) ^ n)
    (hcode : finiteSequenceCode c n = finiteSequenceCode d n) :
    c = d := by
  have hvals : ∀ i : V, i ∈ n → c ‘ i = d ‘ i := by
    exact finiteSequenceCode_values_eq_of_eq (V := V) hn
      (fun i hi ↦ range_subset_of_mem_function hc _
        (SetTheory.value_mem_range hc hi))
      (fun i hi ↦ range_subset_of_mem_function hd _
        (SetTheory.value_mem_range hd hi))
      hcode
  apply subset_antisymm
  · intro p hp
    letI : IsFunction c := IsFunction.of_mem hc
    rcases show ∃ i ∈ n, ∃ y ∈ (ω : V), p = ⟨i, y⟩ₖ from by
        simpa [mem_prod_iff] using subset_prod_of_mem_function hc _ hp with
      ⟨i, hi, y, _hy, rfl⟩
    have hcy : c ‘ i = y := value_eq_of_kpair_mem hc hp
    letI : IsFunction d := IsFunction.of_mem hd
    have hidom : i ∈ domain d := by
      rw [domain_eq_of_mem_function hd]
      exact hi
    exact (IsFunction.value_eq_iff_kpair_mem
      (f := d) (x := i) (y := y) hidom).1
        ((hvals i hi).symm.trans hcy)
  · intro p hp
    letI : IsFunction d := IsFunction.of_mem hd
    rcases show ∃ i ∈ n, ∃ y ∈ (ω : V), p = ⟨i, y⟩ₖ from by
        simpa [mem_prod_iff] using subset_prod_of_mem_function hd _ hp with
      ⟨i, hi, y, _hy, rfl⟩
    have hdy : d ‘ i = y := value_eq_of_kpair_mem hd hp
    letI : IsFunction c := IsFunction.of_mem hc
    have hidom : i ∈ domain c := by
      rw [domain_eq_of_mem_function hc]
      exact hi
    exact (IsFunction.value_eq_iff_kpair_mem
      (f := c) (x := i) (y := y) hidom).1
        ((hvals i hi).trans hdy)

lemma finiteSequenceFunctions_cardLE_omega {n : V} (hn : n ∈ (ω : V)) :
    ((ω : V) ^ n) ≤# (ω : V) := by
  let F : V → V := fun c ↦ finiteSequenceCode c n
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun c ↦ finiteSequenceCode c n)
    definability
  have hFmem : ∀ c ∈ ((ω : V) ^ n), F c ∈ (ω : V) := by
    intro c hc
    exact finiteSequenceCode_mem_omega_of_mem_function (V := V) hn hc
  rcases graph_exists_mem_function_of_definableFunction
      ((ω : V) ^ n) (ω : V) F hFdef hFmem with
    ⟨f, hf, hfGraph⟩
  refine ⟨f, hf, ?_⟩
  intro c d y hcy hdy
  have hc : c ∈ ((ω : V) ^ n) := (mem_of_mem_functions hf hcy).1
  have hd : d ∈ ((ω : V) ^ n) := (mem_of_mem_functions hf hdy).1
  have hyc : y = F c := (hfGraph c hc y).1 hcy
  have hyd : y = F d := (hfGraph d hd y).1 hdy
  exact finiteSequenceCode_injective_on_functions (V := V) hn hc hd
    (by simpa [F] using hyc.symm.trans hyd)

/-- Parameter set for finite-prefix dense product points: pairs `⟨n, c⟩` where
`n ∈ ω` and `c : n → ω`. -/
noncomputable def denseSequencePrefixParameters : V :=
  {p ∈ (ω : V) ×ˢ (℘ ((ω : V) ×ˢ (ω : V))) ;
    kpair.π₂ p ∈ (ω : V) ^ kpair.π₁ p}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_denseSequencePrefixParameters_iff {p : V} :
    p ∈ (denseSequencePrefixParameters : V) ↔
      p ∈ (ω : V) ×ˢ (℘ ((ω : V) ×ˢ (ω : V))) ∧
        kpair.π₂ p ∈ (ω : V) ^ kpair.π₁ p := by
  simp [denseSequencePrefixParameters]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma kpair_mem_denseSequencePrefixParameters_iff {n c : V} :
    ⟨n, c⟩ₖ ∈ (denseSequencePrefixParameters : V) ↔
      n ∈ (ω : V) ∧ c ∈ (ω : V) ^ n := by
  constructor
  · intro hp
    rcases mem_denseSequencePrefixParameters_iff.mp hp with ⟨hpProd, hpFun⟩
    exact ⟨(kpair_mem_iff.mp hpProd).1, by simpa using hpFun⟩
  · intro hp
    refine mem_denseSequencePrefixParameters_iff.mpr ⟨?_, by simpa using hp.2⟩
    have hsub : c ⊆ (ω : V) ×ˢ (ω : V) := by
      intro q hq
      have hqProd : q ∈ n ×ˢ (ω : V) :=
        subset_prod_of_mem_function hp.2 q hq
      rcases mem_prod_iff.mp hqProd with ⟨i, hi, y, hy, rfl⟩
      exact mem_prod_iff.mpr
        ⟨i, IsOrdinal.ω.transitive _ hp.1 _ hi, y, hy, rfl⟩
    exact kpair_mem_iff.mpr ⟨hp.1, mem_power_iff.mpr hsub⟩

lemma denseSequencePrefixParameters_cardLE_omega :
    (denseSequencePrefixParameters : V) ≤# (ω : V) := by
  let F : V → V := fun p ↦
    ⟨kpair.π₁ p, finiteSequenceCode (kpair.π₂ p) (kpair.π₁ p)⟩ₖ
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun p ↦
      ⟨kpair.π₁ p, finiteSequenceCode (kpair.π₂ p) (kpair.π₁ p)⟩ₖ)
    definability
  have hFmem : ∀ p ∈ (denseSequencePrefixParameters : V),
      F p ∈ (ω : V) ×ˢ (ω : V) := by
    intro p hp
    rcases mem_denseSequencePrefixParameters_iff.mp hp with ⟨hpProd, hc⟩
    rcases mem_prod_iff.mp hpProd with ⟨n, hn, c, _hcPow, hpEq⟩
    have hc' : c ∈ (ω : V) ^ n := by
      simpa [hpEq] using hc
    have hcode : finiteSequenceCode c n ∈ (ω : V) :=
      finiteSequenceCode_mem_omega_of_mem_function (V := V) hn hc'
    simpa [F, hpEq] using
      (mem_prod_iff.mpr ⟨n, hn, finiteSequenceCode c n, hcode, rfl⟩)
  rcases graph_exists_mem_function_of_definableFunction
      (denseSequencePrefixParameters : V) ((ω : V) ×ˢ (ω : V))
      F hFdef hFmem with
    ⟨f, hf, hfGraph⟩
  have hfInj : Injective f := by
    intro p q y hpy hqy
    have hp : p ∈ (denseSequencePrefixParameters : V) :=
      (mem_of_mem_functions hf hpy).1
    have hq : q ∈ (denseSequencePrefixParameters : V) :=
      (mem_of_mem_functions hf hqy).1
    rcases mem_denseSequencePrefixParameters_iff.mp hp with ⟨hpProd, hpc⟩
    rcases mem_denseSequencePrefixParameters_iff.mp hq with ⟨hqProd, hqc⟩
    rcases mem_prod_iff.mp hpProd with ⟨np, hpn, cp, _hcpPow, hpEq⟩
    rcases mem_prod_iff.mp hqProd with ⟨nq, _hqn, cq, _hcqPow, hqEq⟩
    have hpEta : p = ⟨kpair.π₁ p, kpair.π₂ p⟩ₖ := by
      rw [hpEq]
      simp
    have hqEta : q = ⟨kpair.π₁ q, kpair.π₂ q⟩ₖ := by
      rw [hqEq]
      simp
    have hyP : y = F p := (hfGraph p hp y).1 hpy
    have hyQ : y = F q := (hfGraph q hq y).1 hqy
    have hpair : F p = F q := hyP.symm.trans hyQ
    have hN : kpair.π₁ p = kpair.π₁ q := (kpair_inj hpair).1
    have hCode :
        finiteSequenceCode (kpair.π₂ p) (kpair.π₁ p) =
          finiteSequenceCode (kpair.π₂ q) (kpair.π₁ p) := by
      simpa [F, hN] using (kpair_inj hpair).2
    have hpc' : kpair.π₂ p ∈ (ω : V) ^ np := by
      simpa [hpEq] using hpc
    have hqcSame : kpair.π₂ q ∈ (ω : V) ^ kpair.π₁ p := by
      simpa [hN.symm] using hqc
    have hqc' : kpair.π₂ q ∈ (ω : V) ^ np := by
      simpa [hpEq] using hqcSame
    have hCode' :
        finiteSequenceCode (kpair.π₂ p) np =
          finiteSequenceCode (kpair.π₂ q) np := by
      simpa [hpEq] using hCode
    have hcEq : kpair.π₂ p = kpair.π₂ q :=
      finiteSequenceCode_injective_on_functions (V := V) hpn hpc' hqc' hCode'
    calc
      p = ⟨kpair.π₁ p, kpair.π₂ p⟩ₖ := hpEta
      _ = ⟨kpair.π₁ q, kpair.π₂ q⟩ₖ := by simp [hN, hcEq]
      _ = q := hqEta.symm
  exact (show (denseSequencePrefixParameters : V) ≤# ((ω : V) ×ˢ (ω : V)) from
    ⟨f, hf, hfInj⟩).trans (omega_prod_cardLE_omega (V := V))

end CountableIndex

/-- The topology generated by a subbasis `S` on `X`. -/
noncomputable def subbasisTopology (S X : V) : V :=
  basisTopology (finiteIntersections S X) X

instance subbasisTopology.definable : ℒₛₑₜ-function₂[V] subbasisTopology := by
  change ℒₛₑₜ-function₂[V] (fun S X ↦ basisTopology (finiteIntersections S X) X)
  definability

lemma subbasisTopology_subset_basisTopology_of_refines {S B X : V}
    (href : ∀ U : V, U ∈ finiteIntersections S X → ∀ x : V, x ∈ U →
      ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U) :
    subbasisTopology S X ⊆ basisTopology B X := by
  change basisTopology (finiteIntersections S X) X ⊆ basisTopology B X
  exact IsBasisOn.basisTopology_subset_of_refines
    (B := finiteIntersections S X) (C := B) (X := X) href

namespace IsTopologyOn

lemma subbasisTopology_subset_of_subset [V ⊧ₘ* 𝗭𝗙] {τ X S : V}
    (h : IsTopologyOn τ X) (hSτ : S ⊆ τ) :
    subbasisTopology S X ⊆ τ := by
  change basisTopology (finiteIntersections S X) X ⊆ τ
  exact IsTopologyOn.basisTopology_subset (τ := τ) (X := X)
    (B := finiteIntersections S X) h (h.finiteIntersections_subset_of_subset hSτ)

end IsTopologyOn

namespace IsSubbasisOn

lemma subbasisTopology_isTopology [V ⊧ₘ* 𝗭𝗙] {S X : V} (h : IsSubbasisOn S X) :
    IsTopologyOn (subbasisTopology S X) X := by
  simpa [subbasisTopology] using
    (h.finiteIntersections_isBasis (V := V)).basisTopology_isTopology

lemma mem_subbasisTopology [V ⊧ₘ* 𝗭𝗙] {S X U : V}
    (h : IsSubbasisOn S X) (hU : U ∈ S) :
    U ∈ subbasisTopology S X := by
  simpa [subbasisTopology] using
    (h.finiteIntersections_isBasis (V := V)).mem_basisTopology
      (h.mem_finiteIntersections hU)

lemma subbasisTopology_eq_basisTopology_of_refined_basis [V ⊧ₘ* 𝗭𝗙] {S B X : V}
    (h : IsSubbasisOn S X)
    (hBopen : B ⊆ subbasisTopology S X)
    (href : ∀ U : V, U ∈ finiteIntersections S X → ∀ x : V, x ∈ U →
      ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U) :
    basisTopology B X = subbasisTopology S X := by
  apply subset_antisymm
  · exact IsTopologyOn.basisTopology_subset (τ := subbasisTopology S X) (X := X)
      (B := B) (h.subbasisTopology_isTopology (V := V)) hBopen
  · exact subbasisTopology_subset_basisTopology_of_refines
      (S := S) (B := B) (X := X) href

end IsSubbasisOn

namespace IsBasisOn

lemma basisTopology_eq_subbasisTopology [V ⊧ₘ* 𝗭𝗙] {B X : V}
    (h : IsBasisOn B X) :
    basisTopology B X = subbasisTopology B X := by
  have hS : IsSubbasisOn B X := h.isSubbasisOn
  exact hS.subbasisTopology_eq_basisTopology_of_refined_basis
    (B := B)
    (hBopen := by
      intro U hU
      simpa [subbasisTopology] using
        (hS.finiteIntersections_isBasis (V := V)).mem_basisTopology
          (hS.mem_finiteIntersections hU))
    (href := by
      intro U hU x hx
      exact h.finiteIntersections_refines hU hx)

lemma subbasisTopology_eq_basisTopology [V ⊧ₘ* 𝗭𝗙] {B X : V}
    (h : IsBasisOn B X) :
    subbasisTopology B X = basisTopology B X :=
  (h.basisTopology_eq_subbasisTopology (V := V)).symm

end IsBasisOn

/-- A family of topological spaces indexed by `I`, encoded as a function whose
values are literal topological-space pairs. -/
def IsTopologicalFamilyOn (F I : V) : Prop :=
  IsFunction F ∧
  domain F = I ∧
  ∀ i : V, i ∈ I →
    F ‘ i = Topology.mk (Topology.space (F ‘ i)) (Topology.topology (F ‘ i)) ∧
      IsTopologicalSpace (F ‘ i)

instance IsTopologicalFamilyOn.definable : ℒₛₑₜ-relation[V] IsTopologicalFamilyOn := by
  change ℒₛₑₜ-relation[V] (fun F I ↦
    IsFunction F ∧
    domain F = I ∧
    ∀ i : V, i ∈ I →
      F ‘ i = Topology.mk (Topology.space (F ‘ i)) (Topology.topology (F ‘ i)) ∧
        IsTopologicalSpace (F ‘ i))
  definability

namespace IsTopologicalFamilyOn

lemma isFunction {F I : V} (h : IsTopologicalFamilyOn F I) : IsFunction F := h.1

lemma domain_eq {F I : V} (h : IsTopologicalFamilyOn F I) : domain F = I := h.2.1

lemma value_eq_mk {F I i : V} (h : IsTopologicalFamilyOn F I) (hi : i ∈ I) :
    F ‘ i = Topology.mk (Topology.space (F ‘ i)) (Topology.topology (F ‘ i)) :=
  (h.2.2 i hi).1

lemma value_isTopologicalSpace {F I i : V} (h : IsTopologicalFamilyOn F I) (hi : i ∈ I) :
    IsTopologicalSpace (F ‘ i) :=
  (h.2.2 i hi).2

lemma mem_function {F I : V} (h : IsTopologicalFamilyOn F I) :
    F ∈ range F ^ I := by
  letI : IsFunction F := h.isFunction
  simpa [h.domain_eq] using IsFunction.mem_function F

lemma value_mem_range {F I i : V} (h : IsTopologicalFamilyOn F I) (hi : i ∈ I) :
    F ‘ i ∈ range F := by
  exact SetTheory.value_mem_range (h.mem_function) hi

end IsTopologicalFamilyOn

/-- The union of the underlying spaces in an indexed family of topological spaces. -/
noncomputable def indexedSpaceUnion (F I : V) : V :=
  {x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range F ; ∃ i : V, i ∈ I ∧ x ∈ Topology.space (F ‘ i)}

lemma indexedSpaceUnion_eq_iff {U F I : V} :
    U = indexedSpaceUnion F I ↔
      ∀ x, x ∈ U ↔ x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range F ∧ ∃ i : V, i ∈ I ∧ x ∈ Topology.space (F ‘ i) := by
  constructor
  · intro h x
    simp [h, indexedSpaceUnion]
  · intro h
    ext x
    exact (h x).trans <| by simp [indexedSpaceUnion]

instance indexedSpaceUnion_eq_definable :
    ℒₛₑₜ-relation₃[V] (fun U F I ↦ U = indexedSpaceUnion F I) := by
  let R : V → V → V → Prop := fun U F I ↦
    ∀ x, x ∈ U ↔ x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range F ∧ ∃ i : V, i ∈ I ∧ x ∈ Topology.space (F ‘ i)
  have hR : ℒₛₑₜ-relation₃[V] R := by
    letI : ℒₛₑₜ-function₁[V] range := range.definable
    letI : ℒₛₑₜ-function₁[V] sUnion := sUnion.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Topology.space := Topology.space.definable
    show ℒₛₑₜ-relation₃[V] (fun U F I ↦
      ∀ x, x ∈ U ↔ x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range F ∧ ∃ i : V, i ∈ I ∧ x ∈ Topology.space (F ‘ i))
    definability
  have hEq : (fun U F I ↦ U = indexedSpaceUnion F I) = R := by
    funext U F I
    exact propext indexedSpaceUnion_eq_iff
  exact hEq ▸ hR

instance indexedSpaceUnion.definable : ℒₛₑₜ-function₂[V] indexedSpaceUnion :=
  indexedSpaceUnion_eq_definable

@[simp] lemma mem_indexedSpaceUnion_iff {F I x : V} :
    x ∈ indexedSpaceUnion F I ↔
      x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range F ∧ ∃ i : V, i ∈ I ∧ x ∈ Topology.space (F ‘ i) := by
  simp [indexedSpaceUnion]

namespace IsTopologicalFamilyOn

lemma mem_indexedSpaceUnion {F I i x : V} (h : IsTopologicalFamilyOn F I)
    (hi : i ∈ I) (hx : x ∈ Topology.space (F ‘ i)) :
    x ∈ indexedSpaceUnion F I := by
  refine (mem_indexedSpaceUnion_iff (F := F) (I := I) (x := x)).2 ?_
  refine ⟨?_, i, hi, hx⟩
  have hFiR : F ‘ i ∈ range F := h.value_mem_range hi
  have hSingleton : ({Topology.space (F ‘ i)} : V) ∈ ⋃ˢ range F := by
    refine mem_sUnion_iff.mpr ⟨F ‘ i, hFiR, ?_⟩
    rw [h.value_eq_mk hi]
    have hmem :
        ({Topology.space (Topology.mk (Topology.space (F ‘ i)) (Topology.topology (F ‘ i)))} : V) ∈
          ({ {Topology.space (F ‘ i)}, {Topology.space (F ‘ i), Topology.topology (F ‘ i)} } : V) := by
      simp [Topology.mk, Topology.space]
    simpa [Topology.mk, kpair] using hmem
  have hSpace : Topology.space (F ‘ i) ∈ ⋃ˢ ⋃ˢ range F := by
    refine mem_sUnion_iff.mpr ⟨{Topology.space (F ‘ i)}, hSingleton, by simp⟩
  exact mem_sUnion_iff.mpr ⟨Topology.space (F ‘ i), hSpace, hx⟩

end IsTopologicalFamilyOn

/-- The Cartesian product of an indexed family of topological spaces, viewed as
the set of functions choosing one point from each coordinate space. -/
noncomputable def productSpace (F I : V) : V :=
  {f ∈ indexedSpaceUnion F I ^ I ; ∀ i : V, i ∈ I → f ‘ i ∈ Topology.space (F ‘ i)}

lemma productSpace_eq_iff {P F I : V} :
    P = productSpace F I ↔
      ∀ f, f ∈ P ↔
        f ∈ indexedSpaceUnion F I ^ I ∧
          ∀ i : V, i ∈ I → f ‘ i ∈ Topology.space (F ‘ i) := by
  constructor
  · intro h f
    simp [h, productSpace]
  · intro h
    ext f
    exact (h f).trans <| by simp [productSpace]

instance productSpace_eq_definable :
    ℒₛₑₜ-relation₃[V] (fun P F I ↦ P = productSpace F I) := by
  let R : V → V → V → Prop := fun P F I ↦
    ∀ f, f ∈ P ↔
      f ∈ indexedSpaceUnion F I ^ I ∧
        ∀ i : V, i ∈ I → f ‘ i ∈ Topology.space (F ‘ i)
  have hR : ℒₛₑₜ-relation₃[V] R := by
    letI : ℒₛₑₜ-function₂[V] indexedSpaceUnion := indexedSpaceUnion.definable
    letI : ℒₛₑₜ-function₂[V] (· ^ ·) := function.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Topology.space := Topology.space.definable
    show ℒₛₑₜ-relation₃[V] (fun P F I ↦
      ∀ f, f ∈ P ↔
        f ∈ indexedSpaceUnion F I ^ I ∧
          ∀ i : V, i ∈ I → f ‘ i ∈ Topology.space (F ‘ i))
    definability
  have hEq : (fun P F I ↦ P = productSpace F I) = R := by
    funext P F I
    exact propext productSpace_eq_iff
  exact hEq ▸ hR

instance productSpace.definable : ℒₛₑₜ-function₂[V] productSpace :=
  productSpace_eq_definable

@[simp] lemma mem_productSpace_iff {F I f : V} :
    f ∈ productSpace F I ↔
      f ∈ indexedSpaceUnion F I ^ I ∧
        ∀ i : V, i ∈ I → f ‘ i ∈ Topology.space (F ‘ i) := by
  simp [productSpace]

lemma denseSequencePrefixProductPoint_mem_productSpace [V ⊧ₘ* 𝗭𝗙]
    {F E N c : V}
    (hF : IsTopologicalFamilyOn F (ω : V))
    (hE : IsDenseSequenceFamilyOn F E (ω : V))
    (hc : c ∈ (ω : V) ^ N) :
    denseSequencePrefixProductPoint E N c ∈ productSpace F (ω : V) := by
  let p : V := denseSequencePrefixProductPoint E N c
  have hspec := denseSequencePrefixProductPoint_spec (V := V) E N c
  letI : IsFunction p := hspec.1
  have hpFun : p ∈ range p ^ domain p := IsFunction.mem_function p
  have hvalSpace : ∀ i : V, i ∈ (ω : V) → p ‘ i ∈ Topology.space (F ‘ i) := by
    intro i hi
    rw [denseSequencePrefixProductPoint_value (V := V) E N c i hi]
    by_cases hiN : i ∈ N
    · rw [denseSequencePrefixValue_of_mem (V := V) hiN]
      have hciω : c ‘ i ∈ (ω : V) := by
        exact range_subset_of_mem_function hc _
          (SetTheory.value_mem_range hc hiN)
      exact (hE.value hi).sequence.value_mem_space hciω
    · rw [denseSequencePrefixValue_of_not_mem (V := V) hiN]
      exact (hE.value hi).sequence.value_mem_space (zero_mem_ω (V := V))
  refine (mem_productSpace_iff (F := F) (I := (ω : V)) (f := p)).2 ?_
  refine ⟨?_, hvalSpace⟩
  apply mem_function.intro
  · intro q hq
    rcases show ∃ i ∈ domain p, ∃ y ∈ range p, q = ⟨i, y⟩ₖ from by
        simpa [mem_prod_iff] using subset_prod_of_mem_function hpFun _ hq with
      ⟨i, hiDom, y, _hyRange, rfl⟩
    have hiω : i ∈ (ω : V) := by
      rw [hspec.2.1] at hiDom
      exact hiDom
    have hpy : p ‘ i = y := value_eq_of_kpair_mem hpFun hq
    exact mem_prod_iff.mpr
      ⟨i, hiω, y, hF.mem_indexedSpaceUnion hiω (by
        simpa [hpy] using hvalSpace i hiω), rfl⟩
  · intro i hi
    refine ExistsUnique.intro (p ‘ i) ?_ ?_
    · have hidom : i ∈ domain p := by
        rw [hspec.2.1]
        exact hi
      exact (IsFunction.value_eq_iff_kpair_mem
        (f := p) (x := i) (y := p ‘ i) hidom).1 rfl
    · intro y hiy
      have hidom : i ∈ domain p := by
        rw [hspec.2.1]
        exact hi
      exact (IsFunction.value_eq_iff_kpair_mem
        (f := p) (x := i) (y := y) hidom).2 hiy |>.symm

/-- A subbasic cylinder in the product space. -/
noncomputable def productCylinder (F I i U : V) : V :=
  {f ∈ productSpace F I ; f ‘ i ∈ U}

lemma productCylinder_eq_iff {C F I i U : V} :
    C = productCylinder F I i U ↔
      ∀ f, f ∈ C ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U := by
  constructor
  · intro h f
    simp [h, productCylinder]
  · intro h
    ext f
    exact (h f).trans <| by simp [productCylinder]

instance productCylinder_eq_definable :
    ℒₛₑₜ-relation₅[V] (fun C F I i U ↦ C = productCylinder F I i U) := by
  let R : V → V → V → V → V → Prop := fun C F I i U ↦
    ∀ f, f ∈ C ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U
  have hR : ℒₛₑₜ-relation₅[V] R := by
    letI : ℒₛₑₜ-function₂[V] productSpace := productSpace.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    show ℒₛₑₜ-relation₅[V] (fun C F I i U ↦
      ∀ f, f ∈ C ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U)
    definability
  have hEq : (fun C F I i U ↦ C = productCylinder F I i U) = R := by
    funext C F I i U
    exact propext productCylinder_eq_iff
  exact hEq ▸ hR

instance productCylinder.definable : ℒₛₑₜ-function₄[V] productCylinder :=
  productCylinder_eq_definable

@[simp] lemma mem_productCylinder_iff {F I i U f : V} :
    f ∈ productCylinder F I i U ↔
      f ∈ productSpace F I ∧ f ‘ i ∈ U := by
  simp [productCylinder]

/-- The cylinder subbasis includes the whole carrier as its unit. This is
essential for the empty indexed product, and redundant for valid nonempty
families. -/
noncomputable def productSubbasis (F I : V) : V :=
  sep (℘ productSpace F I)
    (fun W ↦
      W = productSpace F I ∨ ∃ i : V, i ∈ I ∧ ∃ U : V, U ∈ Topology.topology (F ‘ i) ∧
        ∀ f : V, f ∈ W ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U)
    (by
      letI : ℒₛₑₜ-function₂[V] productSpace := productSpace.definable
      letI : ℒₛₑₜ-function₂[V] value := value.definable
      letI : ℒₛₑₜ-function₁[V] Topology.topology := Topology.topology.definable
      definability)

lemma productSubbasis_eq_iff {S F I : V} :
    S = productSubbasis F I ↔
      ∀ W, W ∈ S ↔
        W ⊆ productSpace F I ∧
          (W = productSpace F I ∨ ∃ i : V, i ∈ I ∧ ∃ U : V, U ∈ Topology.topology (F ‘ i) ∧
            ∀ f : V, f ∈ W ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U) := by
  constructor
  · intro h W
    rw [h, productSubbasis]
    simp [mem_power_iff]
  · intro h
    ext W
    exact (h W).trans (by simp [productSubbasis, mem_power_iff])

instance productSubbasis_eq_definable :
    ℒₛₑₜ-relation₃[V] (fun S F I ↦ S = productSubbasis F I) := by
  let R : V → V → V → Prop := fun S F I ↦
    ∀ W, W ∈ S ↔
      W ⊆ productSpace F I ∧
        (W = productSpace F I ∨ ∃ i : V, i ∈ I ∧ ∃ U : V, U ∈ Topology.topology (F ‘ i) ∧
          ∀ f : V, f ∈ W ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U)
  have hR : ℒₛₑₜ-relation₃[V] R := by
    letI : ℒₛₑₜ-function₂[V] productSpace := productSpace.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Topology.topology := Topology.topology.definable
    show ℒₛₑₜ-relation₃[V] (fun S F I ↦
      ∀ W, W ∈ S ↔
        W ⊆ productSpace F I ∧
          (W = productSpace F I ∨ ∃ i : V, i ∈ I ∧ ∃ U : V, U ∈ Topology.topology (F ‘ i) ∧
            ∀ f : V, f ∈ W ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U))
    definability
  have hEq : (fun S F I ↦ S = productSubbasis F I) = R := by
    funext S F I
    exact propext productSubbasis_eq_iff
  exact hEq ▸ hR

instance productSubbasis.definable : ℒₛₑₜ-function₂[V] productSubbasis :=
  productSubbasis_eq_definable

@[simp] lemma mem_productSubbasis_or_carrier_iff {F I W : V} :
    W ∈ productSubbasis F I ↔
      W ⊆ productSpace F I ∧
        (W = productSpace F I ∨ ∃ i : V, i ∈ I ∧ ∃ U : V, U ∈ Topology.topology (F ‘ i) ∧
          W = productCylinder F I i U) := by
  constructor
  · intro hW
    rw [productSubbasis] at hW
    obtain ⟨hWsub, hSide⟩ := mem_sep_iff.mp hW
    refine ⟨mem_power_iff.mp hWsub, ?_⟩
    rcases hSide with hCarrier | ⟨i, hi, U, hU, hWiff⟩
    · exact Or.inl hCarrier
    · refine Or.inr ⟨i, hi, U, hU, ?_⟩
      ext f
      exact (hWiff f).trans
        (mem_productCylinder_iff (F := F) (I := I) (i := i) (U := U) (f := f)).symm
  · intro hW
    obtain ⟨hWsub, hSide⟩ := hW
    rw [productSubbasis]
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr hWsub, ?_⟩
    rcases hSide with hCarrier | ⟨i, hi, U, hU, hEq⟩
    · exact Or.inl hCarrier
    · exact Or.inr ⟨i, hi, U, hU, by intro f; simp [hEq]⟩

/-- For a nonempty topological family, the carrier itself is a cylinder;
retain the cylinder-only representation used by coordinate proofs. -/
lemma mem_productSubbasis_iff {F I W : V} (hF : IsTopologicalFamilyOn F I)
    [IsNonempty I] :
    W ∈ productSubbasis F I ↔
      W ⊆ productSpace F I ∧
        ∃ i : V, i ∈ I ∧ ∃ U : V, U ∈ Topology.topology (F ‘ i) ∧
          W = productCylinder F I i U := by
  constructor
  · intro hW
    obtain ⟨hWsub, hSide⟩ := mem_productSubbasis_or_carrier_iff.mp hW
    refine ⟨hWsub, ?_⟩
    rcases hSide with hCarrier | hCylinder
    · obtain ⟨i, hi⟩ := (inferInstance : IsNonempty I)
      refine ⟨i, hi, Topology.space (F ‘ i),
        (hF.value_isTopologicalSpace hi).space_mem_topology, ?_⟩
      rw [hCarrier]
      ext f
      constructor
      · intro hf
        exact mem_productCylinder_iff.mpr ⟨hf, (mem_productSpace_iff.mp hf).2 i hi⟩
      · intro hf
        exact (mem_productCylinder_iff.mp hf).1
    · exact hCylinder
  · intro hW
    exact mem_productSubbasis_or_carrier_iff.mpr ⟨hW.1, Or.inr hW.2⟩

lemma productSpace_mem_productSubbasis (F I : V) :
    productSpace F I ∈ productSubbasis F I :=
  mem_productSubbasis_or_carrier_iff.mpr ⟨subset_refl _, Or.inl rfl⟩

/-- The carrier unit makes the native product subbasis cover its space for
every index set, including the empty index set. -/
lemma productSubbasis_isSubbasis_unconditional (F I : V) :
    IsSubbasisOn (productSubbasis F I) (productSpace F I) := by
  ext f
  constructor
  · intro hf
    obtain ⟨W, hW, hfW⟩ := mem_sUnion_iff.mp hf
    exact (mem_productSubbasis_or_carrier_iff.mp hW).1 f hfW
  · intro hf
    exact mem_sUnion_iff.mpr ⟨productSpace F I, productSpace_mem_productSubbasis F I, hf⟩

namespace IsTopologicalFamilyOn

lemma productCylinder_mem_subbasis {F I i U : V} (_h : IsTopologicalFamilyOn F I)
    (hi : i ∈ I) (hU : U ∈ Topology.topology (F ‘ i)) :
    productCylinder F I i U ∈ productSubbasis F I := by
  refine (mem_productSubbasis_or_carrier_iff
    (F := F) (I := I) (W := productCylinder F I i U)).2 ?_
  refine ⟨?_, Or.inr ⟨i, hi, U, hU, rfl⟩⟩
  intro f hf
  exact (mem_productCylinder_iff (F := F) (I := I) (i := i) (U := U) (f := f)).mp hf |>.1

lemma productSubbasis_isSubbasis {F I : V} (_h : IsTopologicalFamilyOn F I)
    (_hI : IsNonempty I) :
    IsSubbasisOn (productSubbasis F I) (productSpace F I) := by
  exact productSubbasis_isSubbasis_unconditional F I

end IsTopologicalFamilyOn

/-- The product topology on an indexed family of topological spaces. -/
noncomputable def productTopology (F I : V) : V :=
  subbasisTopology (productSubbasis F I) (productSpace F I)

instance productTopology.definable : ℒₛₑₜ-function₂[V] productTopology := by
  change ℒₛₑₜ-function₂[V] (fun F I ↦
    subbasisTopology (productSubbasis F I) (productSpace F I))
  definability

lemma productTopology_isTopology_unconditional [V ⊧ₘ* 𝗭𝗙] (F I : V) :
    IsTopologyOn (productTopology F I) (productSpace F I) :=
  (productSubbasis_isSubbasis_unconditional F I).subbasisTopology_isTopology

lemma productTopology_isTopology [V ⊧ₘ* 𝗭𝗙] {F I : V} (h : IsTopologicalFamilyOn F I)
    (hI : IsNonempty I) :
    IsTopologyOn (productTopology F I) (productSpace F I) := by
  exact (h.productSubbasis_isSubbasis hI).subbasisTopology_isTopology

/-- The product topological space of an indexed family. -/
noncomputable def productTopologicalSpace (F I : V) : V :=
  Topology.mk (productSpace F I) (productTopology F I)

instance productTopologicalSpace.definable : ℒₛₑₜ-function₂[V] productTopologicalSpace := by
  change ℒₛₑₜ-function₂[V] (fun F I ↦ Topology.mk (productSpace F I) (productTopology F I))
  definability

@[simp] lemma space_productTopologicalSpace (F I : V) :
    Topology.space (productTopologicalSpace F I) = productSpace F I := by
  simp [productTopologicalSpace]

@[simp] lemma topology_productTopologicalSpace (F I : V) :
    Topology.topology (productTopologicalSpace F I) = productTopology F I := by
  simp [productTopologicalSpace]

lemma productTopologicalSpace_isTopologicalSpace_unconditional [V ⊧ₘ* 𝗭𝗙] (F I : V) :
    IsTopologicalSpace (productTopologicalSpace F I) := by
  show IsTopologyOn (Topology.topology (productTopologicalSpace F I))
    (Topology.space (productTopologicalSpace F I))
  simpa only [topology_productTopologicalSpace, space_productTopologicalSpace] using
    productTopology_isTopology_unconditional (V := V) F I

lemma productTopologicalSpace_isTopologicalSpace [V ⊧ₘ* 𝗭𝗙] {F I : V}
    (h : IsTopologicalFamilyOn F I) (hI : IsNonempty I) :
    IsTopologicalSpace (productTopologicalSpace F I) := by
  show IsTopologyOn (Topology.topology (productTopologicalSpace F I))
    (Topology.space (productTopologicalSpace F I))
  simpa only [topology_productTopologicalSpace, space_productTopologicalSpace] using
    productTopology_isTopology (V := V) h hI

lemma exists_omega_common_superset {N K : V}
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V)) :
    ∃ L : V, L ∈ (ω : V) ∧ N ⊆ L ∧ K ⊆ L := by
  letI : IsOrdinal N := IsOrdinal.nat hN
  letI : IsOrdinal K := IsOrdinal.nat hK
  rcases IsOrdinal.subset_or_supset (α := N) (β := K) with hNK | hKN
  · exact ⟨K, hK, hNK, fun z hz => hz⟩
  · exact ⟨N, hN, fun z hz => hz, hKN⟩

lemma exists_omega_function_update [V ⊧ₘ* 𝗭𝗙] {N c i m : V}
    (hN : N ∈ (ω : V)) (hc : c ∈ (ω : V) ^ N)
    (hi : i ∈ (ω : V)) (hm : m ∈ (ω : V)) :
    ∃ L c' : V, L ∈ (ω : V) ∧ N ⊆ L ∧ i ∈ L ∧
      c' ∈ (ω : V) ^ L ∧ c' ‘ i = m ∧
      ∀ j : V, j ∈ N → j ≠ i → c' ‘ j = c ‘ j := by
  classical
  rcases exists_omega_common_superset (V := V) hN (ω_succ_closed hi) with
    ⟨L, hL, hNL, hSuccL⟩
  let Update : V → V → Prop := fun j y ↦
    (j = i ∧ y = m) ∨
      (j ≠ i ∧ j ∈ N ∧ y = c ‘ j) ∨
        (j ≠ i ∧ j ∉ N ∧ y = (0 : V))
  have hUpdateDef : ℒₛₑₜ-relation[V] Update := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    dsimp [Update]
    definability
  have hUpdateMem : ∀ j : V, j ∈ L → ∀ y : V, Update j y → y ∈ (ω : V) := by
    intro j _hjL y hy
    rcases hy with h | h | h
    · simpa [h.2] using hm
    · have hcj : c ‘ j ∈ (ω : V) :=
        range_subset_of_mem_function hc _
          (SetTheory.value_mem_range hc h.2.1)
      simpa [h.2.2] using hcj
    · simp [h.2.2]
  have hUpdateFun : ∀ j : V, j ∈ L → ∃! y : V, Update j y := by
    intro j _hjL
    by_cases hji : j = i
    · refine ExistsUnique.intro m (Or.inl ⟨hji, rfl⟩) ?_
      intro y hy
      rcases hy with h | h | h
      · exact h.2
      · exact False.elim (h.1 hji)
      · exact False.elim (h.1 hji)
    · by_cases hjN : j ∈ N
      · refine ExistsUnique.intro (c ‘ j) (Or.inr (Or.inl ⟨hji, hjN, rfl⟩)) ?_
        intro y hy
        rcases hy with h | h | h
        · exact False.elim (hji h.1)
        · exact h.2.2
        · exact False.elim (h.2.1 hjN)
      · refine ExistsUnique.intro (0 : V) (Or.inr (Or.inr ⟨hji, hjN, rfl⟩)) ?_
        intro y hy
        rcases hy with h | h | h
        · exact False.elim (hji h.1)
        · exact False.elim (hjN h.2.1)
        · exact h.2.2
  rcases replacement_graph_exists_on_of_definableRelation
      L Update hUpdateDef hUpdateFun with
    ⟨c', hc'Func, hc'Dom, hc'Graph⟩
  letI : IsFunction c' := hc'Func
  have hiL : i ∈ L := hSuccL _ (mem_succ_self i)
  have hc' : c' ∈ (ω : V) ^ L := by
    apply mem_function.intro
    · intro p hp
      rcases show ∃ j ∈ domain c', ∃ y ∈ range c', p = ⟨j, y⟩ₖ from by
          simpa [mem_prod_iff] using
            subset_prod_of_mem_function (IsFunction.mem_function c') _ hp with
        ⟨j, hjDom, y, _hyRange, rfl⟩
      have hjL : j ∈ L := by simpa [hc'Dom] using hjDom
      have hyω : y ∈ (ω : V) := hUpdateMem j hjL y ((hc'Graph j hjL y).1 hp)
      simpa [mem_prod_iff] using And.intro hjL hyω
    · intro j hjL
      rcases hUpdateFun j hjL with ⟨y, hy, hyuniq⟩
      refine ExistsUnique.intro y ((hc'Graph j hjL y).2 hy) ?_
      intro z hz
      exact hyuniq z ((hc'Graph j hjL z).1 hz)
  have hc'i : c' ‘ i = m := by
    have hidom : i ∈ domain c' := by
      rw [hc'Dom]
      exact hiL
    have hpair : ⟨i, c' ‘ i⟩ₖ ∈ c' :=
      (IsFunction.value_eq_iff_kpair_mem (f := c') (x := i)
        (y := c' ‘ i) hidom).mp rfl
    have hval : Update i (c' ‘ i) := (hc'Graph i hiL (c' ‘ i)).1 hpair
    rcases hval with h | h | h
    · exact h.2
    · exact False.elim (h.1 rfl)
    · exact False.elim (h.1 rfl)
  refine ⟨L, c', hL, hNL, hiL, hc', hc'i, ?_⟩
  intro j hjN hji
  have hjL : j ∈ L := hNL _ hjN
  have hjdom : j ∈ domain c' := by
    rw [hc'Dom]
    exact hjL
  have hpair : ⟨j, c' ‘ j⟩ₖ ∈ c' :=
    (IsFunction.value_eq_iff_kpair_mem (f := c') (x := j)
      (y := c' ‘ j) hjdom).mp rfl
  have hval : Update j (c' ‘ j) := (hc'Graph j hjL (c' ‘ j)).1 hpair
  rcases hval with h | h | h
  · exact False.elim (hji h.1)
  · exact h.2.2
  · exact False.elim (h.2.1 hjN)

lemma exists_nat_bound_for_finite_pair_firsts [V ⊧ₘ* 𝗭𝗙] {R : V}
    (hRfin : IsFinite R)
    (hRfst : ∀ p : V, p ∈ R → kpair.π₁ p ∈ (ω : V)) :
    ∃ N : V, N ∈ (ω : V) ∧
      ∀ p : V, p ∈ R → kpair.π₁ p ∈ N := by
  rcases hRfin with ⟨n, hnω, hRn⟩
  rcases CardEQ.exists_bijective (V := V) hRn with ⟨e, he⟩
  let g : V := inverse e
  have hg : Bijective g n R := by
    dsimp [g]
    exact he.symm
  have hgFun : g ∈ R ^ n := hg.mem_function
  let P : V → Prop := fun k ↦
    k ⊆ n →
      ∃ N : V, N ∈ (ω : V) ∧
        ∀ p : V, p ∈ image g k → kpair.π₁ p ∈ N
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-function₂[V] image := image.definable
    change ℒₛₑₜ-predicate[V] (fun k : V ↦
      k ⊆ n →
        ∃ N : V, N ∈ (ω : V) ∧
          ∀ p : V, p ∈ image g k → kpair.π₁ p ∈ N)
    definability
  have hAll : ∀ k : V, k ∈ (ω : V) → P k := by
    refine naturalNumber_induction (V := V) (P := P) hP ?_ ?_
    · intro _h0n
      refine ⟨0, zero_mem_ω (V := V), ?_⟩
      intro p hp
      rcases mem_image_iff.mp hp with ⟨j, hj0, _hjp⟩
      exact False.elim (not_mem_empty hj0)
    · intro k hkω ih hsuccn
      have hksubn : k ⊆ n := by
        intro j hjk
        exact hsuccn j (mem_succ_iff.mpr (Or.inr hjk))
      rcases ih hksubn with ⟨N, hNω, hN⟩
      have hkn : k ∈ n := hsuccn k (mem_succ_self k)
      have hgkRange : g ‘ k ∈ range g := SetTheory.value_mem_range hgFun hkn
      have hgkR : g ‘ k ∈ R := by
        simpa [hg.range_eq] using hgkRange
      have hfstω : kpair.π₁ (g ‘ k) ∈ (ω : V) := hRfst (g ‘ k) hgkR
      rcases exists_omega_common_superset (V := V) hNω
          (ω_succ_closed hfstω) with
        ⟨L, hLω, hNL, hSuccL⟩
      refine ⟨L, hLω, ?_⟩
      intro p hp
      rcases mem_image_iff.mp hp with ⟨j, hjsucc, hjp⟩
      rcases mem_succ_iff.mp hjsucc with hjeq | hjk
      · have hpEq : p = g ‘ k := by
          have hval : g ‘ j = p := value_eq_of_kpair_mem hgFun hjp
          simpa [hjeq] using hval.symm
        rw [hpEq]
        exact hSuccL _ (mem_succ_self (kpair.π₁ (g ‘ k)))
      · exact hNL _ (hN p (mem_image_iff.mpr ⟨j, hjk, hjp⟩))
  rcases hAll n hnω (fun y hy ↦ hy) with ⟨N, hNω, hN⟩
  refine ⟨N, hNω, ?_⟩
  intro p hpR
  have hpRange : p ∈ range g := by simpa [hg.range_eq] using hpR
  rcases mem_range_iff.mp hpRange with ⟨j, hjp⟩
  have hjn : j ∈ n := (mem_of_mem_functions hgFun hjp).1
  exact hN p (mem_image_iff.mpr ⟨j, hjn, hjp⟩)

set_option maxHeartbeats 800000 in
lemma exists_productSubbasis_representation_set [V ⊧ₘ* 𝗭𝗙] {F G x : V}
    (hF : IsTopologicalFamilyOn F (ω : V))
    (hGsub : G ⊆ productSubbasis F (ω : V))
    (hGfin : IsFinite G) (hGne : IsNonempty G)
    (hxG : x ∈ ⋂ˢ G) :
    ∃ R : V, IsFinite R ∧
      (∀ p : V, p ∈ R →
        ∃ i : V, i ∈ (ω : V) ∧ ∃ U : V,
          U ∈ Topology.topology (F ‘ i) ∧
          p = ⟨i, U⟩ₖ ∧ x ‘ i ∈ U) ∧
      (∀ W : V, W ∈ G →
        ∃ i : V, i ∈ (ω : V) ∧ ∃ U : V,
          U ∈ Topology.topology (F ‘ i) ∧
          ⟨i, U⟩ₖ ∈ R ∧ W = productCylinder F (ω : V) i U) := by
  rcases hGfin with ⟨n, hnω, hGn⟩
  rcases CardEQ.exists_bijective (V := V) hGn with ⟨e, he⟩
  let g : V := inverse e
  have hg : Bijective g n G := by
    dsimp [g]
    exact he.symm
  have hgFun : g ∈ G ^ n := hg.mem_function
  let Valid : V → Prop := fun R ↦
    ∀ p : V, p ∈ R →
      ∃ i : V, i ∈ (ω : V) ∧ ∃ U : V,
        U ∈ Topology.topology (F ‘ i) ∧
        p = ⟨i, U⟩ₖ ∧ x ‘ i ∈ U
  have hValid : ℒₛₑₜ-predicate[V] Valid := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Topology.topology := Topology.topology.definable
    dsimp [Valid]
    definability
  let Covers : V → V → Prop := fun R k ↦
    ∀ W : V, W ∈ image g k →
      ∃ i : V, i ∈ (ω : V) ∧ ∃ U : V,
        U ∈ Topology.topology (F ‘ i) ∧
        ⟨i, U⟩ₖ ∈ R ∧ W = productCylinder F (ω : V) i U
  let CoversFormula : V → V → Prop := fun R k ↦
    ∀ W : V, W ∈ image g k →
      ∃ i : V, i ∈ (ω : V) ∧ ∃ U : V,
        U ∈ Topology.topology (F ‘ i) ∧
        ⟨i, U⟩ₖ ∈ R ∧
        ∀ f : V, f ∈ W ↔ f ∈ productSpace F (ω : V) ∧ f ‘ i ∈ U
  have hCoversFormula : ℒₛₑₜ-relation[V] CoversFormula := by
    letI : ℒₛₑₜ-function₂[V] image := image.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Topology.topology := Topology.topology.definable
    letI : ℒₛₑₜ-function₂[V] productSpace := productSpace.definable
    dsimp [CoversFormula]
    definability
  have hCoversEq : Covers = CoversFormula := by
    funext R k
    apply propext
    constructor
    · intro h W hW
      rcases h W hW with ⟨i, hiω, U, hUopen, hpR, hWeq⟩
      exact ⟨i, hiω, U, hUopen, hpR, by
        intro f
        rw [hWeq]
        exact mem_productCylinder_iff⟩
    · intro h W hW
      rcases h W hW with ⟨i, hiω, U, hUopen, hpR, hWiff⟩
      exact ⟨i, hiω, U, hUopen, hpR,
        (productCylinder_eq_iff (C := W) (F := F) (I := (ω : V))
          (i := i) (U := U)).2 hWiff⟩
  have hCovers : ℒₛₑₜ-relation[V] Covers := by
    simpa [hCoversEq] using hCoversFormula
  let P : V → Prop := fun k ↦
    k ⊆ n → ∃ R : V, IsFinite R ∧ Valid R ∧ Covers R k
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-predicate[V] Valid := hValid
    letI : ℒₛₑₜ-relation[V] Covers := hCovers
    dsimp [P]
    definability
  have hAll : ∀ k : V, k ∈ (ω : V) → P k := by
    refine naturalNumber_induction (V := V) (P := P) hP ?_ ?_
    · intro _h0n
      refine ⟨∅, IsFinite.of_mem_ω (V := V) zero_mem_ω, ?_, ?_⟩
      · intro p hp
        exact False.elim (not_mem_empty hp)
      · intro W hW
        rcases mem_image_iff.mp hW with ⟨j, hj0, _hjW⟩
        exact False.elim (not_mem_empty hj0)
    · intro k hkω ih hsuccn
      have hksubn : k ⊆ n := by
        intro j hjk
        exact hsuccn j (mem_succ_iff.mpr (Or.inr hjk))
      rcases ih hksubn with ⟨R, hRfin, hRvalid, hRcovers⟩
      have hkn : k ∈ n := hsuccn k (mem_succ_self k)
      have hgkRange : g ‘ k ∈ range g := SetTheory.value_mem_range hgFun hkn
      have hgkG : g ‘ k ∈ G := by
        simpa [hg.range_eq] using hgkRange
      rcases (mem_productSubbasis_iff
          (F := F) (I := (ω : V)) (W := g ‘ k) hF).mp (hGsub _ hgkG) with
        ⟨_hWsub, i, hiω, U, hUopen, hWeq⟩
      have hxW : x ∈ g ‘ k := by
        letI : IsNonempty G := hGne
        exact mem_sInter_iff_of_nonempty.mp hxG (g ‘ k) hgkG
      have hxiU : x ‘ i ∈ U := by
        have hxC : x ∈ productCylinder F (ω : V) i U := by
          simpa [hWeq] using hxW
        exact (mem_productCylinder_iff
          (F := F) (I := (ω : V)) (i := i) (U := U) (f := x)).mp hxC |>.2
      have hR'fin : IsFinite (insert ⟨i, U⟩ₖ R) := by
        have hsingle : IsFinite ({⟨i, U⟩ₖ} : V) := singleton_isFinite ⟨i, U⟩ₖ
        change IsFinite ({⟨i, U⟩ₖ} ∪ R)
        exact hsingle.union (V := V) hRfin
      refine ⟨insert ⟨i, U⟩ₖ R, hR'fin, ?_, ?_⟩
      · intro p hp
        rcases mem_insert.mp hp with hpEq | hpR
        · subst hpEq
          exact ⟨i, hiω, U, hUopen, rfl, hxiU⟩
        · exact hRvalid p hpR
      · intro W hW
        rcases mem_image_iff.mp hW with ⟨j, hjsucc, hjW⟩
        rcases mem_succ_iff.mp hjsucc with hjeq | hjk
        · have hWgk : W = g ‘ k := by
            have hval : g ‘ j = W := value_eq_of_kpair_mem hgFun hjW
            simpa [hjeq] using hval.symm
          subst hWgk
          refine ⟨i, hiω, U, hUopen, ?_, hWeq⟩
          change ⟨i, U⟩ₖ ∈ insert ⟨i, U⟩ₖ R
          exact mem_insert.mpr (Or.inl rfl)
        · rcases hRcovers W (mem_image_iff.mpr ⟨j, hjk, hjW⟩) with
            ⟨iW, hiW, UW, hUW, hpR, hWEq⟩
          refine ⟨iW, hiW, UW, hUW, ?_, hWEq⟩
          change ⟨iW, UW⟩ₖ ∈ insert ⟨i, U⟩ₖ R
          exact mem_insert.mpr (Or.inr hpR)
  rcases hAll n hnω (fun y hy ↦ hy) with ⟨R, hRfin, hRvalid, hRcoversImage⟩
  refine ⟨R, hRfin, hRvalid, ?_⟩
  intro W hWG
  have hWRange : W ∈ range g := by simpa [hg.range_eq] using hWG
  rcases mem_range_iff.mp hWRange with ⟨j, hjW⟩
  have hjn : j ∈ n := (mem_of_mem_functions hgFun hjW).1
  exact hRcoversImage W (mem_image_iff.mpr ⟨j, hjn, hjW⟩)

lemma denseSequence_meets_finite_open_intersection [V ⊧ₘ* 𝗭𝗙] {T s x H : V}
    (hT : IsTopologicalSpace T) (hs : IsDenseSequenceIn T s)
    (hx : x ∈ Topology.space T)
    (hHsub : H ⊆ Topology.topology T)
    (hHfin : IsFinite H) (hHne : IsNonempty H)
    (hxH : x ∈ ⋂ˢ H) :
    ∃ m : V, m ∈ (ω : V) ∧ s ‘ m ∈ ⋂ˢ H := by
  have hHopen : ⋂ˢ H ∈ Topology.topology T :=
    hT.isTopologyOn.sInter_mem_of_finite_nonempty hHsub hHfin hHne
  have hN : IsNeighborhood T x (⋂ˢ H) :=
    IsNeighborhood.of_open hT hHopen hxH
  rcases (hs.dense hT).meets_neighborhood hx hN with ⟨y, hy⟩
  rcases mem_inter_iff.mp hy with ⟨hyH, hyRange⟩
  rcases mem_range_iff.mp hyRange with ⟨m, hmy⟩
  have hmω : m ∈ (ω : V) := (mem_of_mem_functions hs.sequence.mem_function hmy).1
  have hval : s ‘ m = y := value_eq_of_kpair_mem hs.sequence.mem_function hmy
  exact ⟨m, hmω, by simpa [hval] using hyH⟩

set_option maxHeartbeats 1200000 in
lemma exists_denseSequencePrefixParameter_meets_finite_product_constraints
    [V ⊧ₘ* 𝗭𝗙] {F E R x : V}
    (hF : IsTopologicalFamilyOn F (ω : V))
    (hE : IsDenseSequenceFamilyOn F E (ω : V))
    (hx : x ∈ productSpace F (ω : V))
    (hRfin : IsFinite R)
    (hRvalid : ∀ p : V, p ∈ R →
      ∃ i : V, i ∈ (ω : V) ∧ ∃ U : V,
        U ∈ Topology.topology (F ‘ i) ∧ p = ⟨i, U⟩ₖ ∧ x ‘ i ∈ U) :
    ∃ N c : V, N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N ∧
      ∀ p : V, p ∈ R → ∀ i U : V, p = ⟨i, U⟩ₖ →
        i ∈ (ω : V) → U ∈ Topology.topology (F ‘ i) →
          (denseSequencePrefixProductPoint E N c) ‘ i ∈ U := by
  rcases hRfin with ⟨n, hnω, hRn⟩
  rcases CardEQ.exists_bijective (V := V) hRn with ⟨e, he⟩
  let g : V := inverse e
  have hg : Bijective g n R := by
    dsimp [g]
    exact he.symm
  have hgFun : g ∈ R ^ n := hg.mem_function
  let Cover : V → V → Prop := fun N R₀ ↦
    ∀ p : V, p ∈ R₀ → kpair.π₁ p ∈ N
  have hCoverDef : ℒₛₑₜ-relation[V] Cover := by
    dsimp [Cover]
    definability
  let Sat : V → V → V → Prop := fun N c R₀ ↦
    ∀ p : V, p ∈ R₀ → ∀ i U : V, p = ⟨i, U⟩ₖ →
      i ∈ (ω : V) → U ∈ Topology.topology (F ‘ i) →
        (denseSequencePrefixProductPoint E N c) ‘ i ∈ U
  have hSatDef : ℒₛₑₜ-relation₃[V] Sat := by
    letI : ℒₛₑₜ-function₃[V] denseSequencePrefixProductPoint :=
      denseSequencePrefixProductPoint.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Topology.topology := Topology.topology.definable
    dsimp [Sat]
    definability
  let P : V → Prop := fun k ↦
    k ⊆ n → ∃ N c : V, N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N ∧
      Cover N (image g k) ∧ Sat N c (image g k)
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-relation[V] Cover := hCoverDef
    letI : ℒₛₑₜ-relation₃[V] Sat := hSatDef
    letI : ℒₛₑₜ-function₂[V] image := image.definable
    dsimp [P]
    definability
  have hAll : ∀ k : V, k ∈ (ω : V) → P k := by
    refine naturalNumber_induction (V := V) (P := P) hP ?_ ?_
    · intro _h0n
      refine ⟨0, ∅, zero_mem_ω (V := V), ?_, ?_, ?_⟩
      · apply mem_function.intro
        · intro p hp
          exact False.elim (not_mem_empty hp)
        · intro z hz
          exact False.elim (not_mem_empty hz)
      · intro p hp
        rcases mem_image_iff.mp hp with ⟨j, hj0, _hjp⟩
        exact False.elim (not_mem_empty hj0)
      · intro p hp
        rcases mem_image_iff.mp hp with ⟨j, hj0, _hjp⟩
        exact False.elim (not_mem_empty hj0)
    · intro k hkω ih hsuccn
      have hksubn : k ⊆ n := by
        intro j hjk
        exact hsuccn j (mem_succ_iff.mpr (Or.inr hjk))
      rcases ih hksubn with ⟨N, c, hNω, hc, hCover, hSat⟩
      have hkn : k ∈ n := hsuccn k (mem_succ_self k)
      have hgkRange : g ‘ k ∈ range g := SetTheory.value_mem_range hgFun hkn
      have hgkR : g ‘ k ∈ R := by
        simpa [hg.range_eq] using hgkRange
      rcases hRvalid (g ‘ k) hgkR with
        ⟨i, hiω, U, hUopen, hgkEq, hxiU⟩
      let Rnext : V := insert ⟨i, U⟩ₖ (image g k)
      have hImageSubR : image g k ⊆ R := by
        intro p hp
        rcases mem_image_iff.mp hp with ⟨j, hjk, hjp⟩
        have hjn : j ∈ n := hksubn _ hjk
        have hpRange : p ∈ range g := by
          exact mem_range_iff.mpr ⟨j, hjp⟩
        simpa [hg.range_eq] using hpRange
      have hImageFin : IsFinite (image g k) :=
        IsFinite.of_subset (V := V) hImageSubR
          (show IsFinite R from ⟨n, hnω, hRn⟩)
      have hRnextFin : IsFinite Rnext := by
        have hsingle : IsFinite ({⟨i, U⟩ₖ} : V) := singleton_isFinite ⟨i, U⟩ₖ
        change IsFinite ({⟨i, U⟩ₖ} ∪ image g k)
        exact hsingle.union (V := V) hImageFin
      let H : V := {O ∈ Topology.topology (F ‘ i) ; ⟨i, O⟩ₖ ∈ Rnext}
      have hHsub : H ⊆ Topology.topology (F ‘ i) := by
        intro O hO
        exact (mem_sep_iff.mp hO).1
      have hUH : U ∈ H := by
        refine mem_sep_iff.mpr ⟨hUopen, ?_⟩
        dsimp [Rnext]
        exact mem_insert.mpr (Or.inl rfl)
      have hHne : IsNonempty H := ⟨U, hUH⟩
      have hHfin : IsFinite H := by
        let J : V → V := fun O ↦ ⟨i, O⟩ₖ
        have hJdef : ℒₛₑₜ-function₁[V] J := by
          change ℒₛₑₜ-function₁[V] (fun O ↦ ⟨i, O⟩ₖ)
          definability
        have hJmem : ∀ O : V, O ∈ H → J O ∈ Rnext := by
          intro O hO
          exact (mem_sep_iff.mp hO).2
        rcases graph_exists_mem_function_of_definableFunction
            H Rnext J hJdef hJmem with
          ⟨jfun, hjfun, hjGraph⟩
        have hJinj : Injective jfun := by
          intro O₁ O₂ y hO₁y hO₂y
          have hO₁H : O₁ ∈ H := (mem_of_mem_functions hjfun hO₁y).1
          have hO₂H : O₂ ∈ H := (mem_of_mem_functions hjfun hO₂y).1
          have hy₁ : y = J O₁ := (hjGraph O₁ hO₁H y).1 hO₁y
          have hy₂ : y = J O₂ := (hjGraph O₂ hO₂H y).1 hO₂y
          exact (kpair_inj (hy₁.symm.trans hy₂)).2
        rcases hRnextFin with ⟨r, hrω, hRr⟩
        exact IsFinite.of_cardLE_mem_ω (V := V)
          ((show H ≤# Rnext from ⟨jfun, hjfun, hJinj⟩).trans hRr.le) hrω
      have hxiSpace : x ‘ i ∈ Topology.space (F ‘ i) :=
        (mem_productSpace_iff (F := F) (I := (ω : V)) (f := x)).mp hx |>.2 i hiω
      have hxH : x ‘ i ∈ ⋂ˢ H := by
        letI : IsNonempty H := hHne
        rw [mem_sInter_iff_of_nonempty]
        intro O hOH
        rcases mem_sep_iff.mp hOH with ⟨_hOopen, hpairRnext⟩
        rcases mem_insert.mp hpairRnext with hpairEq | hpairOld
        · have hOU : O = U := (kpair_inj hpairEq).2
          simpa [hOU] using hxiU
        · have hpairR : ⟨i, O⟩ₖ ∈ R := hImageSubR _ hpairOld
          rcases hRvalid ⟨i, O⟩ₖ hpairR with
            ⟨j, _hjω, W, _hWopen, hEq, hxjW⟩
          rcases kpair_inj hEq with ⟨hij, hOW⟩
          simpa [hij, hOW] using hxjW
      rcases denseSequence_meets_finite_open_intersection
          (V := V) (T := F ‘ i) (s := E ‘ i) (x := x ‘ i) (H := H)
          (hF.value_isTopologicalSpace hiω) (hE.value hiω)
          hxiSpace hHsub hHfin hHne hxH with
        ⟨m, hmω, hmH⟩
      rcases exists_omega_function_update (V := V) hNω hc hiω hmω with
        ⟨L, c', hLω, hNL, hiL, hc', hc'i, hc'old⟩
      have hNewCoord : (denseSequencePrefixProductPoint E L c') ‘ i ∈ U := by
        have hval :
            (denseSequencePrefixProductPoint E L c') ‘ i = (E ‘ i) ‘ m := by
          rw [denseSequencePrefixProductPoint_value (V := V) E L c' i hiω]
          rw [denseSequencePrefixValue_of_mem (V := V) hiL]
          rw [hc'i]
        have hsubU : ⋂ˢ H ⊆ U :=
          sInter_subset_of_mem_of_nonempty (x := U) (y := H) hUH
        simpa [hval] using hsubU _ hmH
      refine ⟨L, c', hLω, hc', ?_, ?_⟩
      · intro p hp
        rcases mem_image_iff.mp hp with ⟨j, hjsucc, hjp⟩
        rcases mem_succ_iff.mp hjsucc with hjEq | hjk
        · have hpEq : p = g ‘ k := by
            have hval : g ‘ j = p := value_eq_of_kpair_mem hgFun hjp
            simpa [hjEq] using hval.symm
          have hpi : kpair.π₁ p = i := by
            rw [hpEq, hgkEq]
            simp
          simpa [hpi] using hiL
        · have hpOld : p ∈ image g k := mem_image_iff.mpr ⟨j, hjk, hjp⟩
          exact hNL _ (hCover p hpOld)
      · intro p hp a B hpEq haω hBopen
        rcases mem_image_iff.mp hp with ⟨j, hjsucc, hjp⟩
        rcases mem_succ_iff.mp hjsucc with hjEq | hjk
        · have hpG : p = g ‘ k := by
            have hval : g ‘ j = p := value_eq_of_kpair_mem hgFun hjp
            simpa [hjEq] using hval.symm
          have hpair : ⟨a, B⟩ₖ = ⟨i, U⟩ₖ := by
            rw [← hpEq, hpG, hgkEq]
          rcases kpair_inj hpair with ⟨hai, hBU⟩
          simpa [hai, hBU] using hNewCoord
        · have hpOld : p ∈ image g k := mem_image_iff.mpr ⟨j, hjk, hjp⟩
          by_cases hai : a = i
          · have hBH : B ∈ H := by
              refine mem_sep_iff.mpr ⟨by simpa [hai] using hBopen, ?_⟩
              dsimp [Rnext]
              refine mem_insert.mpr (Or.inr ?_)
              simpa [hpEq, hai] using hpOld
            have hsubB : ⋂ˢ H ⊆ B :=
              sInter_subset_of_mem_of_nonempty (x := B) (y := H) hBH
            have hval :
                (denseSequencePrefixProductPoint E L c') ‘ a = (E ‘ i) ‘ m := by
              rw [denseSequencePrefixProductPoint_value (V := V) E L c' a haω]
              rw [denseSequencePrefixValue_of_mem (V := V) (by simpa [hai] using hiL)]
              have hc'a : c' ‘ a = m := by simpa [hai] using hc'i
              rw [hc'a]
              simp [hai]
            simpa [hval] using hsubB _ hmH
          · have haN : a ∈ N := by
              have hpa : kpair.π₁ p = a := by
                rw [hpEq]
                simp
              simpa [hpa] using hCover p hpOld
            have haL : a ∈ L := hNL _ haN
            have hvalNew :
                (denseSequencePrefixProductPoint E L c') ‘ a =
                  (E ‘ a) ‘ (c' ‘ a) := by
              rw [denseSequencePrefixProductPoint_value (V := V) E L c' a haω]
              rw [denseSequencePrefixValue_of_mem (V := V) haL]
            have hvalOld :
                (denseSequencePrefixProductPoint E N c) ‘ a =
                  (E ‘ a) ‘ (c ‘ a) := by
              rw [denseSequencePrefixProductPoint_value (V := V) E N c a haω]
              rw [denseSequencePrefixValue_of_mem (V := V) haN]
            have hc'a : c' ‘ a = c ‘ a := hc'old a haN hai
            have htransfer :
                (denseSequencePrefixProductPoint E L c') ‘ a =
                  (denseSequencePrefixProductPoint E N c) ‘ a := by
              rw [hvalNew, hvalOld, hc'a]
            rw [htransfer]
            exact hSat p hpOld a B hpEq haω hBopen
  rcases hAll n hnω (fun y hy ↦ hy) with ⟨N, c, hNω, hc, _hCover, hSat⟩
  refine ⟨N, c, hNω, hc, ?_⟩
  intro p hpR i U hpEq hiω hUopen
  have hpRange : p ∈ range g := by simpa [hg.range_eq] using hpR
  rcases mem_range_iff.mp hpRange with ⟨j, hjp⟩
  have hjn : j ∈ n := (mem_of_mem_functions hgFun hjp).1
  exact hSat p (mem_image_iff.mpr ⟨j, hjn, hjp⟩) i U hpEq hiω hUopen

/-- If a countable enumeration of product points refines every finite-intersection
basic neighborhood, its range is dense in the product topology.  The indexing
set is a subset of `ω × ω`, so countability is available without developing a
separate finite-sequence coding. -/
lemma productTopologicalSpace_separable_of_countable_dense_refinement [V ⊧ₘ* 𝗭𝗙]
    {F A e : V}
    (hF : IsTopologicalFamilyOn F (ω : V))
    (hA : A ⊆ (ω : V) ×ˢ (ω : V))
    (he : e ∈ productSpace F (ω : V) ^ A)
    (href : ∀ x : V, x ∈ productSpace F (ω : V) →
      ∀ U : V, U ∈ finiteIntersections (productSubbasis F (ω : V))
          (productSpace F (ω : V)) →
        x ∈ U → ∃ p : V, p ∈ A ∧ e ‘ p ∈ U) :
    IsSeparable (productTopologicalSpace F (ω : V)) := by
  let X : V := productSpace F (ω : V)
  let D : V := range e
  have _hProductTopologicalSpace : IsTopologicalSpace (productTopologicalSpace F (ω : V)) :=
    productTopologicalSpace_isTopologicalSpace (V := V) hF
      (inferInstance : IsNonempty (ω : V))
  have hDcount : D ≤# (ω : V) := by
    dsimp [D]
    exact range_cardLE_omega_of_mem_function_subset_omega_prod (V := V) hA he
  letI : IsFunction e := IsFunction.of_mem he
  have hDdense : IsDense (productTopologicalSpace F (ω : V)) D := by
    refine ⟨?_, ?_⟩
    · intro y hyD
      rcases mem_range_iff.mp hyD with ⟨p, hpy⟩
      have hyX : y ∈ X := by
        dsimp [X]
        exact (mem_of_mem_functions he hpy).2
      simpa [productTopologicalSpace, X] using hyX
    · intro x hxSpace U hU
      have hxX : x ∈ X := by
        simpa [productTopologicalSpace, X] using hxSpace
      rcases hU.2 with ⟨Vopen, hVopen, hxV, hVsubU⟩
      have hVsubbasis : Vopen ∈ subbasisTopology (productSubbasis F (ω : V)) X := by
        simpa [productTopologicalSpace, productTopology, X] using hVopen
      have hVbasis :
          Vopen ∈ basisTopology
            (finiteIntersections (productSubbasis F (ω : V)) X) X := by
        simpa [subbasisTopology] using hVsubbasis
      rcases (mem_basisTopology_iff
        (B := finiteIntersections (productSubbasis F (ω : V)) X)
        (X := X) (U := Vopen)).mp hVbasis with ⟨_hVsubX, hVloc⟩
      rcases hVloc x hxV with ⟨B, hBbasic, hxB, hBsubV⟩
      rcases href x hxX B (by simpa [X] using hBbasic) hxB with ⟨p, hpA, hepB⟩
      have hpDom : p ∈ domain e := by
        simpa [domain_eq_of_mem_function he] using hpA
      have hpe : ⟨p, e ‘ p⟩ₖ ∈ e :=
        (IsFunction.value_eq_iff_kpair_mem (f := e) (x := p)
          (y := e ‘ p) hpDom).mp rfl
      have heD : e ‘ p ∈ D := by
        dsimp [D]
        exact mem_range_iff.mpr ⟨p, hpe⟩
      refine ⟨e ‘ p, mem_inter_iff.mpr ⟨?_, heD⟩⟩
      exact hVsubU (e ‘ p) (hBsubV (e ‘ p) hepB)
  exact ⟨D, hDcount, hDdense⟩

/-- If a countable family of product points refines every finite-intersection
basic neighborhood, its range is dense in the product topology. -/
lemma productTopologicalSpace_separable_of_countable_dense_refinement_of_cardLE [V ⊧ₘ* 𝗭𝗙]
    {F A e : V}
    (hF : IsTopologicalFamilyOn F (ω : V))
    (hA : A ≤# (ω : V))
    (he : e ∈ productSpace F (ω : V) ^ A)
    (href : ∀ x : V, x ∈ productSpace F (ω : V) →
      ∀ U : V, U ∈ finiteIntersections (productSubbasis F (ω : V))
          (productSpace F (ω : V)) →
        x ∈ U → ∃ p : V, p ∈ A ∧ e ‘ p ∈ U) :
    IsSeparable (productTopologicalSpace F (ω : V)) := by
  let X : V := productSpace F (ω : V)
  let D : V := range e
  have _hProductTopologicalSpace : IsTopologicalSpace (productTopologicalSpace F (ω : V)) :=
    productTopologicalSpace_isTopologicalSpace (V := V) hF
      (inferInstance : IsNonempty (ω : V))
  have hDcount : D ≤# (ω : V) := by
    dsimp [D]
    exact range_cardLE_omega_of_mem_function_of_cardLE_omega (V := V) hA he
  letI : IsFunction e := IsFunction.of_mem he
  have hDdense : IsDense (productTopologicalSpace F (ω : V)) D := by
    refine ⟨?_, ?_⟩
    · intro y hyD
      rcases mem_range_iff.mp hyD with ⟨p, hpy⟩
      have hyX : y ∈ X := by
        dsimp [X]
        exact (mem_of_mem_functions he hpy).2
      simpa [productTopologicalSpace, X] using hyX
    · intro x hxSpace U hU
      have hxX : x ∈ X := by
        simpa [productTopologicalSpace, X] using hxSpace
      rcases hU.2 with ⟨Vopen, hVopen, hxV, hVsubU⟩
      have hVsubbasis : Vopen ∈ subbasisTopology (productSubbasis F (ω : V)) X := by
        simpa [productTopologicalSpace, productTopology, X] using hVopen
      have hVbasis :
          Vopen ∈ basisTopology
            (finiteIntersections (productSubbasis F (ω : V)) X) X := by
        simpa [subbasisTopology] using hVsubbasis
      rcases (mem_basisTopology_iff
        (B := finiteIntersections (productSubbasis F (ω : V)) X)
        (X := X) (U := Vopen)).mp hVbasis with ⟨_hVsubX, hVloc⟩
      rcases hVloc x hxV with ⟨B, hBbasic, hxB, hBsubV⟩
      rcases href x hxX B (by simpa [X] using hBbasic) hxB with ⟨p, hpA, hepB⟩
      have hpDom : p ∈ domain e := by
        simpa [domain_eq_of_mem_function he] using hpA
      have hpe : ⟨p, e ‘ p⟩ₖ ∈ e :=
        (IsFunction.value_eq_iff_kpair_mem (f := e) (x := p)
          (y := e ‘ p) hpDom).mp rfl
      have heD : e ‘ p ∈ D := by
        dsimp [D]
        exact mem_range_iff.mpr ⟨p, hpe⟩
      refine ⟨e ‘ p, mem_inter_iff.mpr ⟨?_, heD⟩⟩
      exact hVsubU (e ‘ p) (hBsubV (e ‘ p) hepB)
  exact ⟨D, hDcount, hDdense⟩

/-- Countable-product separability with the dense sequences supplied in
advance.  No countable choice is used: finite product choices are coded by
`denseSequencePrefixParameters`. -/
lemma productTopologicalSpace_separable_of_dense_sequences [V ⊧ₘ* 𝗭𝗙]
    {F E : V}
    (hF : IsTopologicalFamilyOn F (ω : V))
    (hE : IsDenseSequenceFamilyOn F E (ω : V)) :
    IsSeparable (productTopologicalSpace F (ω : V)) := by
  let A : V := denseSequencePrefixParameters
  let Φ : V → V := fun p ↦
    denseSequencePrefixProductPoint E (kpair.π₁ p) (kpair.π₂ p)
  have hΦdef : ℒₛₑₜ-function₁[V] Φ := by
    letI : ℒₛₑₜ-function₃[V] denseSequencePrefixProductPoint :=
      denseSequencePrefixProductPoint.definable
    change ℒₛₑₜ-function₁[V] (fun p ↦
      denseSequencePrefixProductPoint E (kpair.π₁ p) (kpair.π₂ p))
    definability
  have hΦmem : ∀ p : V, p ∈ A → Φ p ∈ productSpace F (ω : V) := by
    intro p hp
    have hpA : p ∈ (denseSequencePrefixParameters : V) := by simpa [A] using hp
    rcases mem_denseSequencePrefixParameters_iff.mp hpA with ⟨hpProd, hc⟩
    have hn : kpair.π₁ p ∈ (ω : V) := by
      rcases mem_prod_iff.mp hpProd with ⟨n, hn, c, _hc, hpEq⟩
      simpa [hpEq]
    dsimp [Φ]
    exact denseSequencePrefixProductPoint_mem_productSpace
      (V := V) (F := F) (E := E) hF hE hc
  rcases graph_exists_mem_function_of_definableFunction
      A (productSpace F (ω : V)) Φ hΦdef hΦmem with
    ⟨e, he, heGraph⟩
  have href : ∀ x : V, x ∈ productSpace F (ω : V) →
      ∀ U : V, U ∈ finiteIntersections (productSubbasis F (ω : V))
          (productSpace F (ω : V)) →
        x ∈ U → ∃ p : V, p ∈ A ∧ e ‘ p ∈ U := by
    intro x hx U hU hxU
    rcases (mem_finiteIntersections_iff
        (S := productSubbasis F (ω : V))
        (X := productSpace F (ω : V)) (U := U)).mp hU with
      ⟨_hUX, G, hGsub, hGfin, hGne, hUeq⟩
    have hxG : x ∈ ⋂ˢ G := by simpa [hUeq] using hxU
    rcases exists_productSubbasis_representation_set
        (V := V) (F := F) (G := G) (x := x)
        hF hGsub hGfin hGne hxG with
      ⟨R, hRfin, hRvalid, hRcover⟩
    rcases exists_denseSequencePrefixParameter_meets_finite_product_constraints
        (V := V) (F := F) (E := E) (R := R) (x := x)
        hF hE hx hRfin hRvalid with
      ⟨N, c, hNω, hc, hSat⟩
    let p : V := ⟨N, c⟩ₖ
    have hpA : p ∈ A := by
      dsimp [p, A]
      exact kpair_mem_denseSequencePrefixParameters_iff.mpr ⟨hNω, hc⟩
    let y : V := denseSequencePrefixProductPoint E N c
    have hey : e ‘ p = y := by
      letI : IsFunction e := IsFunction.of_mem he
      have hpDom : p ∈ domain e := by
        rw [domain_eq_of_mem_function he]
        exact hpA
      have hpair : ⟨p, e ‘ p⟩ₖ ∈ e :=
        (IsFunction.value_eq_iff_kpair_mem (f := e) (x := p)
          (y := e ‘ p) hpDom).mp rfl
      have hval : e ‘ p = Φ p := (heGraph p hpA (e ‘ p)).1 hpair
      simpa [Φ, p, y]
        using hval
    have hyG : y ∈ ⋂ˢ G := by
      letI : IsNonempty G := hGne
      rw [mem_sInter_iff_of_nonempty]
      intro W hWG
      rcases hRcover W hWG with
        ⟨i, hiω, O, hOopen, hpairR, hWeq⟩
      have hyProd : y ∈ productSpace F (ω : V) := by
        dsimp [y]
        exact denseSequencePrefixProductPoint_mem_productSpace
          (V := V) (F := F) (E := E) hF hE hc
      have hyiO : y ‘ i ∈ O := by
        dsimp [y]
        exact hSat ⟨i, O⟩ₖ hpairR i O rfl hiω hOopen
      have hyC : y ∈ productCylinder F (ω : V) i O :=
        (mem_productCylinder_iff
          (F := F) (I := (ω : V)) (i := i) (U := O) (f := y)).2
          ⟨hyProd, hyiO⟩
      simpa [hWeq] using hyC
    refine ⟨p, hpA, ?_⟩
    simpa [hey, hUeq] using hyG
  exact productTopologicalSpace_separable_of_countable_dense_refinement_of_cardLE
    (V := V) (F := F) (A := A) (e := e) hF
    (by
      dsimp [A]
      exact denseSequencePrefixParameters_cardLE_omega (V := V))
    he href

/-- The constant indexed family whose every coordinate is the discrete space on `X`. -/
noncomputable def constantDiscreteFamily (X I : V) : V :=
  I ×ˢ ({discreteSpace X} : V)

instance constantDiscreteFamily.definable :
    ℒₛₑₜ-function₂[V] constantDiscreteFamily := by
  change ℒₛₑₜ-function₂[V] (fun X I ↦ I ×ˢ ({discreteSpace X} : V))
  definability

lemma constantDiscreteFamily_mem_function (X I : V) :
    constantDiscreteFamily X I ∈ ({discreteSpace X} : V) ^ I := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    exact hp
  · intro i hi
    refine ExistsUnique.intro (discreteSpace X) ?_ ?_
    · simp [constantDiscreteFamily, mem_prod_iff, hi]
    · intro y hy
      rcases mem_prod_iff.mp hy with ⟨i', _hi', y', hy', hpair⟩
      have hyEq : y = y' := (kpair_inj hpair).2
      have hy'D : y' = discreteSpace X := by simpa using hy'
      exact hyEq.trans hy'D

@[simp] lemma constantDiscreteFamily_value (X I i : V) (hi : i ∈ I) :
    (constantDiscreteFamily X I) ‘ i = discreteSpace X := by
  have hf : constantDiscreteFamily X I ∈ ({discreteSpace X} : V) ^ I :=
    constantDiscreteFamily_mem_function X I
  have hpair : ⟨i, discreteSpace X⟩ₖ ∈ constantDiscreteFamily X I := by
    simp [constantDiscreteFamily, mem_prod_iff, hi]
  exact value_eq_of_kpair_mem hf hpair

lemma constantSingletonFamily_mem_function (a I : V) :
    I ×ˢ ({a} : V) ∈ ({a} : V) ^ I := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    exact hp
  · intro i hi
    refine ExistsUnique.intro a ?_ ?_
    · simp [mem_prod_iff, hi]
    · intro y hy
      rcases mem_prod_iff.mp hy with ⟨i', _hi', y', hy', hpair⟩
      have hyEq : y = y' := (kpair_inj hpair).2
      have hy'A : y' = a := by simpa using hy'
      exact hyEq.trans hy'A

@[simp] lemma constantSingletonFamily_value (a I i : V) (hi : i ∈ I) :
    (I ×ˢ ({a} : V)) ‘ i = a := by
  have hf : I ×ˢ ({a} : V) ∈ ({a} : V) ^ I :=
    constantSingletonFamily_mem_function (V := V) a I
  have hpair : ⟨i, a⟩ₖ ∈ I ×ˢ ({a} : V) := by
    simp [mem_prod_iff, hi]
  exact value_eq_of_kpair_mem hf hpair

lemma constantDiscreteFamily_isDenseSequenceFamilyOn_of_denseSequence
    {X s : V} (hs : IsDenseSequenceIn (discreteSpace X) s) :
    IsDenseSequenceFamilyOn (constantDiscreteFamily X (ω : V))
      ((ω : V) ×ˢ ({s} : V)) (ω : V) := by
  have hE : ((ω : V) ×ˢ ({s} : V)) ∈ ({s} : V) ^ (ω : V) :=
    constantSingletonFamily_mem_function (V := V) s (ω : V)
  refine ⟨IsFunction.of_mem hE, domain_eq_of_mem_function hE, ?_⟩
  intro i hi
  have hEval : ((ω : V) ×ˢ ({s} : V)) ‘ i = s :=
    constantSingletonFamily_value (V := V) s (ω : V) i hi
  have hFval : (constantDiscreteFamily X (ω : V)) ‘ i = discreteSpace X :=
    constantDiscreteFamily_value (V := V) X (ω : V) i hi
  simpa [hEval, hFval] using hs

lemma constantDiscreteFamily_isTopologicalFamilyOn (X I : V) :
    IsTopologicalFamilyOn (constantDiscreteFamily X I) I := by
  have hf : constantDiscreteFamily X I ∈ ({discreteSpace X} : V) ^ I :=
    constantDiscreteFamily_mem_function X I
  refine ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf, ?_⟩
  intro i hi
  have hval : (constantDiscreteFamily X I) ‘ i = discreteSpace X :=
    constantDiscreteFamily_value X I i hi
  constructor
  · rw [hval]
    simp [discreteSpace]
  · rw [hval]
    exact discreteSpace_isTopologicalSpace X

lemma constantDiscreteProductSpace_isSeparable_of_subset_omega [V ⊧ₘ* 𝗭𝗙]
    {X a : V} (hXω : X ⊆ (ω : V)) (ha : a ∈ X) :
    IsSeparable (productTopologicalSpace (constantDiscreteFamily X (ω : V)) (ω : V)) := by
  rcases exists_denseSequenceIn_discreteSpace_of_subset_omega
      (V := V) hXω ha with
    ⟨s, hs⟩
  exact productTopologicalSpace_separable_of_dense_sequences
    (V := V) (F := constantDiscreteFamily X (ω : V))
    (E := ((ω : V) ×ˢ ({s} : V)))
    (constantDiscreteFamily_isTopologicalFamilyOn (V := V) X (ω : V))
    (constantDiscreteFamily_isDenseSequenceFamilyOn_of_denseSequence
      (V := V) (X := X) (s := s) hs)

/-- The constant family of two-point discrete spaces indexed by `ω`. -/
noncomputable def cantorFamily : V :=
  constantDiscreteFamily (2 : V) (ω : V)

/-- Cantor space, as the countable product of the discrete two-point space. -/
noncomputable def cantorSpace : V :=
  productTopologicalSpace (cantorFamily : V) (ω : V)

lemma cantorFamily_isTopologicalFamilyOn :
    IsTopologicalFamilyOn (cantorFamily : V) (ω : V) := by
  simpa [cantorFamily] using
    constantDiscreteFamily_isTopologicalFamilyOn (X := (2 : V)) (I := (ω : V))

@[simp] lemma space_cantorSpace :
    Topology.space (cantorSpace : V) = productSpace (cantorFamily : V) (ω : V) := by
  simp [cantorSpace]

@[simp] lemma topology_cantorSpace :
    Topology.topology (cantorSpace : V) = productTopology (cantorFamily : V) (ω : V) := by
  simp [cantorSpace]

lemma cantorSpace_isTopologicalSpace [V ⊧ₘ* 𝗭𝗙] :
    IsTopologicalSpace (cantorSpace : V) := by
  simpa [cantorSpace] using
    productTopologicalSpace_isTopologicalSpace (V := V)
      (h := cantorFamily_isTopologicalFamilyOn (V := V)) (hI := (inferInstance : IsNonempty (ω : V)))

lemma cantorSpace_isSeparable_of_countable_dense_refinement [V ⊧ₘ* 𝗭𝗙] {A e : V}
    (hA : A ⊆ (ω : V) ×ˢ (ω : V))
    (he : e ∈ Topology.space (cantorSpace : V) ^ A)
    (href : ∀ x : V, x ∈ Topology.space (cantorSpace : V) →
      ∀ U : V, U ∈ finiteIntersections (productSubbasis (cantorFamily : V) (ω : V))
          (Topology.space (cantorSpace : V)) →
        x ∈ U → ∃ p : V, p ∈ A ∧ e ‘ p ∈ U) :
    IsSeparable (cantorSpace : V) := by
  refine productTopologicalSpace_separable_of_countable_dense_refinement
    (V := V) (F := (cantorFamily : V)) (A := A) (e := e)
    (cantorFamily_isTopologicalFamilyOn (V := V)) hA ?_ ?_
  · simpa [cantorSpace] using he
  · intro x hx U hU hxU
    exact href x (by simpa [cantorSpace] using hx) U
      (by simpa [cantorSpace] using hU) hxU

lemma cantorSpace_isSeparable [V ⊧ₘ* 𝗭𝗙] :
    IsSeparable (cantorSpace : V) := by
  have h2ω : (2 : V) ⊆ (ω : V) := by
    intro x hx
    rcases (mem_two_iff (V := V) x).mp hx with rfl | rfl
    · exact zero_mem_ω (V := V)
    · exact one_mem_ω (V := V)
  have h0 : (0 : V) ∈ (2 : V) := by simp
  simpa [cantorSpace, cantorFamily] using
    constantDiscreteProductSpace_isSeparable_of_subset_omega
      (V := V) (X := (2 : V)) (a := (0 : V)) h2ω h0

/-- The constant family of countable discrete spaces indexed by `ω`. -/
noncomputable def baireFamily : V :=
  constantDiscreteFamily (ω : V) (ω : V)

/-- Baire space, as the countable product of the discrete space `ω`. -/
noncomputable def baireSpace : V :=
  productTopologicalSpace (baireFamily : V) (ω : V)

lemma baireFamily_isTopologicalFamilyOn :
    IsTopologicalFamilyOn (baireFamily : V) (ω : V) := by
  simpa [baireFamily] using
    constantDiscreteFamily_isTopologicalFamilyOn (X := (ω : V)) (I := (ω : V))

@[simp] lemma space_baireSpace :
    Topology.space (baireSpace : V) = productSpace (baireFamily : V) (ω : V) := by
  simp [baireSpace]

@[simp] lemma topology_baireSpace :
    Topology.topology (baireSpace : V) = productTopology (baireFamily : V) (ω : V) := by
  simp [baireSpace]

lemma baireSpace_isTopologicalSpace [V ⊧ₘ* 𝗭𝗙] :
    IsTopologicalSpace (baireSpace : V) := by
  simpa [baireSpace] using
    productTopologicalSpace_isTopologicalSpace (V := V)
      (h := baireFamily_isTopologicalFamilyOn (V := V)) (hI := (inferInstance : IsNonempty (ω : V)))

lemma baireSpace_isSeparable_of_countable_dense_refinement [V ⊧ₘ* 𝗭𝗙] {A e : V}
    (hA : A ⊆ (ω : V) ×ˢ (ω : V))
    (he : e ∈ Topology.space (baireSpace : V) ^ A)
    (href : ∀ x : V, x ∈ Topology.space (baireSpace : V) →
      ∀ U : V, U ∈ finiteIntersections (productSubbasis (baireFamily : V) (ω : V))
          (Topology.space (baireSpace : V)) →
        x ∈ U → ∃ p : V, p ∈ A ∧ e ‘ p ∈ U) :
    IsSeparable (baireSpace : V) := by
  refine productTopologicalSpace_separable_of_countable_dense_refinement
    (V := V) (F := (baireFamily : V)) (A := A) (e := e)
    (baireFamily_isTopologicalFamilyOn (V := V)) hA ?_ ?_
  · simpa [baireSpace] using he
  · intro x hx U hU hxU
    exact href x (by simpa [baireSpace] using hx) U
      (by simpa [baireSpace] using hU) hxU

lemma baireSpace_isSeparable [V ⊧ₘ* 𝗭𝗙] :
    IsSeparable (baireSpace : V) := by
  simpa [baireSpace, baireFamily] using
    constantDiscreteProductSpace_isSeparable_of_subset_omega
      (V := V) (X := (ω : V)) (a := (0 : V))
      (fun _ hx ↦ hx) (zero_mem_ω (V := V))

section Metric

variable [V ⊧ₘ* 𝗭𝗙]

lemma realZero_lt_realOne : realLT realZero (realOne : V) := by
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have h1Rat : rationalOfNat (1 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) one_mem_ω
  have h01Rat : rationalLT (rationalOfNat (0 : V)) (rationalOfNat (1 : V)) :=
    (rationalPos_iff_zero_lt (V := V) h1Rat).1 (rationalOne_pos (V := V))
  simpa [realZero, realOne] using
    (realOfRational_lt_iff (V := V) h0Rat h1Rat).2 h01Rat

lemma realOne_ne_realZero : (realOne : V) ≠ realZero := by
  intro h
  exact ((ssubset_def (x := realZero) (y := (realOne : V))).1
    (realZero_lt_realOne (V := V)).2.2).2 h.symm

omit [V ⊧ₘ* 𝗭𝗙] in
lemma real_ne_zero_of_pos {x : V} (hxPos : realLT realZero x) :
    x ≠ realZero := by
  intro h
  exact ((ssubset_def (x := realZero) (y := x)).1 hxPos.2.2).2 h.symm

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_irrefl {x : V} :
    ¬ realLT x x := by
  intro hxx
  exact SSubset.irrefl x hxx.2.2

omit [V ⊧ₘ* 𝗭𝗙] in
lemma not_realLT_of_realLE {x y : V} (hxy : realLE x y) :
    ¬ realLT y x := by
  intro hyx
  exact realLT_irrefl (V := V)
    (realLT_of_realLT_of_realLE (V := V) hyx hxy)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_trans {x y z : V} (hxy : realLT x y) (hyz : realLT y z) :
    realLT x z :=
  realLT_of_realLT_of_realLE (V := V) hxy (realLE_of_realLT (V := V) hyz)

lemma realLE_self_add_of_nonneg_right {x y : V}
    (hx : x ∈ (reals : V)) (hy0 : realLE realZero y) :
    realLE x (realAdd x y) := by
  have h := realLE_add_left (V := V) hx hy0
  simpa [realAdd_zero_right (V := V) hx] using h

lemma realLE_self_add_of_nonneg_left {x y : V}
    (hx0 : realLE realZero x) (hy : y ∈ (reals : V)) :
    realLE y (realAdd x y) := by
  have h := realLE_add_right (V := V) hx0 hy
  simpa [realAdd_zero_left (V := V) hy] using h

noncomputable def realMin (x y : V) : V :=
  open Classical in if _hxy : realLE x y then x else y

instance realMin.definable : ℒₛₑₜ-function₂[V] realMin := by
  have hR : ℒₛₑₜ-relation₃[V] (fun z x y : V ↦
      (realLE x y ∧ z = x) ∨ (¬ realLE x y ∧ z = y)) := by
    definability
  have hEq : (fun z x y : V ↦ z = realMin x y) =
      (fun z x y : V ↦ (realLE x y ∧ z = x) ∨
        (¬ realLE x y ∧ z = y)) := by
    funext z x y
    exact propext <| by
      by_cases hxy : realLE x y
      · simp [realMin, hxy]
      · simp [realMin, hxy]
  show ℒₛₑₜ-relation₃[V] (fun z x y : V ↦ z = realMin x y)
  exact hEq ▸ hR

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMin_eq_left {x y : V} (hxy : realLE x y) :
    realMin x y = x := by
  simp [realMin, hxy]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMin_eq_right {x y : V} (hxy : ¬ realLE x y) :
    realMin x y = y := by
  simp [realMin, hxy]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMin_mem_reals {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMin x y ∈ (reals : V) := by
  by_cases hxy : realLE x y
  · simpa [realMin, hxy] using hx
  · simpa [realMin, hxy] using hy

lemma realMin_le_left {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE (realMin x y) x := by
  by_cases hxy : realLE x y
  · simpa [realMin, hxy] using realLE_refl (V := V) hx
  · rcases realLE_total (V := V) hx hy with hxy' | hyx
    · exact False.elim (hxy hxy')
    · simpa [realMin, hxy] using hyx

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMin_le_right {x y : V}
    (_hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE (realMin x y) y := by
  by_cases hxy : realLE x y
  · rw [realMin_eq_left (V := V) hxy]
    exact hxy
  · rw [realMin_eq_right (V := V) hxy]
    exact realLE_refl (V := V) hy

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLE_realMin {x y z : V}
    (hzx : realLE z x) (hzy : realLE z y) :
    realLE z (realMin x y) := by
  by_cases hxy : realLE x y
  · simpa [realMin, hxy] using hzx
  · simpa [realMin, hxy] using hzy

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMin_nonneg {x y : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) :
    realLE realZero (realMin x y) :=
  realLE_realMin (V := V) hx0 hy0

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMin_pos {x y : V}
    (hxPos : realLT realZero x) (hyPos : realLT realZero y) :
    realLT realZero (realMin x y) := by
  by_cases hxy : realLE x y
  · simpa [realMin, hxy] using hxPos
  · simpa [realMin, hxy] using hyPos

lemma realMin_lt_of_lt_left {x y ε : V}
    (hy : y ∈ (reals : V)) (hxε : realLT x ε) :
    realLT (realMin x y) ε :=
  realLT_of_realLE_of_realLT (V := V)
    (realMin_le_left (V := V) hxε.1 hy) hxε

lemma realMin_one_triangle {a b c : V}
    (ha0 : realLE realZero a) (hb0 : realLE realZero b)
    (hc_le : realLE c (realAdd a b)) :
    realLE (realMin c (realOne : V))
      (realAdd (realMin a (realOne : V)) (realMin b (realOne : V))) := by
  have h1 : (realOne : V) ∈ (reals : V) := realOne_mem_reals (V := V)
  have hc : c ∈ (reals : V) := hc_le.1
  have hminc_le_c : realLE (realMin c (realOne : V)) c :=
    realMin_le_left (V := V) hc h1
  have hminc_le_one : realLE (realMin c (realOne : V)) (realOne : V) :=
    realMin_le_right (V := V) hc h1
  by_cases ha1 : realLE a (realOne : V)
  · by_cases hb1 : realLE b (realOne : V)
    · have hmina : realMin a (realOne : V) = a :=
        realMin_eq_left (V := V) ha1
      have hminb : realMin b (realOne : V) = b :=
        realMin_eq_left (V := V) hb1
      simpa [hmina, hminb] using realLE_trans (V := V) hminc_le_c hc_le
    · have hminb : realMin b (realOne : V) = realOne :=
        realMin_eq_right (V := V) hb1
      have h1le : realLE (realOne : V) (realAdd a (realOne : V)) :=
        realLE_self_add_of_nonneg_left (V := V) ha0 h1
      have hle : realLE (realMin c (realOne : V)) (realAdd a (realOne : V)) :=
        realLE_trans (V := V) hminc_le_one h1le
      have hmina : realMin a (realOne : V) = a :=
        realMin_eq_left (V := V) ha1
      simpa [hmina, hminb] using hle
  · by_cases hb1 : realLE b (realOne : V)
    · have hmina : realMin a (realOne : V) = realOne :=
        realMin_eq_right (V := V) ha1
      have hminb : realMin b (realOne : V) = b :=
        realMin_eq_left (V := V) hb1
      have h1le : realLE (realOne : V) (realAdd (realOne : V) b) :=
        realLE_self_add_of_nonneg_right (V := V) h1 hb0
      have hle : realLE (realMin c (realOne : V)) (realAdd (realOne : V) b) :=
        realLE_trans (V := V) hminc_le_one h1le
      simpa [hmina, hminb] using hle
    · have hmina : realMin a (realOne : V) = realOne :=
        realMin_eq_right (V := V) ha1
      have hminb : realMin b (realOne : V) = realOne :=
        realMin_eq_right (V := V) hb1
      have h1le : realLE (realOne : V) (realAdd (realOne : V) (realOne : V)) :=
        realLE_self_add_of_nonneg_right (V := V) h1 (realZero_le_realOne (V := V))
      have hle :
          realLE (realMin c (realOne : V)) (realAdd (realOne : V) (realOne : V)) :=
        realLE_trans (V := V) hminc_le_one h1le
      simpa [hmina, hminb] using hle

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_of_realMin_lt_of_le_right {x y ε : V}
    (_hx : x ∈ (reals : V)) (_hy : y ∈ (reals : V))
    (hmin : realLT (realMin x y) ε) (hεy : realLE ε y) :
    realLT x ε := by
  by_cases hxy : realLE x y
  · simpa [realMin, hxy] using hmin
  · have hyε : realLT y ε := by
      simpa [realMin, hxy] using hmin
    exact False.elim ((not_realLT_of_realLE (V := V) hεy) hyε)

lemma realInv_pos {x : V} (hxPos : realLT realZero x) :
    realLT realZero (realInv x) := by
  have hx : x ∈ (reals : V) := hxPos.2.1
  have hx0 : realLE realZero x := realLE_of_realLT (V := V) hxPos
  have hxNe : x ≠ realZero := real_ne_zero_of_pos (V := V) hxPos
  have hinv0 : realLE realZero (realInv x) := by
    rw [realInv_eq_realInvPos_of_nonneg (V := V) hx0]
    exact realZero_le_realInvPos (V := V) hxPos
  have hinvNe : realZero ≠ realInv x := by
    intro h
    apply realOne_ne_realZero (V := V)
    calc
      (realOne : V) = realMul x (realInv x) := by
            symm
            exact realMul_inv_right (V := V) hx hxNe
      _ = realMul x realZero := by rw [← h]
      _ = realZero := by rw [realMul_zero_right (V := V)]
  exact realLT_of_realLE_of_ne (V := V) hinv0 hinvNe

lemma realLT_of_realMul_lt_realMul_left_of_pos {c x y : V}
    (hcPos : realLT realZero c) (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hxy : realLT (realMul c x) (realMul c y)) :
    realLT x y := by
  have hc : c ∈ (reals : V) := hcPos.2.1
  have hcNe : c ≠ realZero := real_ne_zero_of_pos (V := V) hcPos
  have hinvPos : realLT realZero (realInv c) := realInv_pos (V := V) hcPos
  have hinv : realInv c ∈ (reals : V) := hinvPos.2.1
  have hmul := realLT_mul_right_of_pos (V := V) hxy hinvPos
  have hleft :
      realMul (realMul c x) (realInv c) = x := by
    calc
      realMul (realMul c x) (realInv c)
          = realMul (realMul x c) (realInv c) := by
              rw [realMul_comm (V := V) hc hx]
      _ = realMul x (realMul c (realInv c)) := by
              rw [realMul_assoc (V := V) hx hc hinv]
      _ = realMul x realOne := by
              rw [realMul_inv_right (V := V) hc hcNe]
      _ = x := by
              rw [realMul_one_right (V := V) hx]
  have hright :
      realMul (realMul c y) (realInv c) = y := by
    calc
      realMul (realMul c y) (realInv c)
          = realMul (realMul y c) (realInv c) := by
              rw [realMul_comm (V := V) hc hy]
      _ = realMul y (realMul c (realInv c)) := by
              rw [realMul_assoc (V := V) hy hc hinv]
      _ = realMul y realOne := by
              rw [realMul_inv_right (V := V) hc hcNe]
      _ = y := by
              rw [realMul_one_right (V := V) hy]
  simpa [hleft, hright] using hmul

instance realMulNonneg.definable : ℒₛₑₜ-function₂[V] realMulNonneg := by
  have hBody : ℒₛₑₜ-relation₄[V] (fun p z x y : V ↦
      p ∈ z ↔
        p ∈ (rationals : V) ∧
          (rationalLT p (rationalOfNat (0 : V)) ∨
            ∃ a : V, a ∈ x ∧ rationalPos a ∧
              ∃ b : V, b ∈ y ∧ rationalPos b ∧ rationalLT p (rationalMul a b))) := by
    definability
  have hRdef : ℒₛₑₜ-relation₃[V] (fun z x y : V ↦
      ∀ p : V, p ∈ z ↔
        p ∈ (rationals : V) ∧
          (rationalLT p (rationalOfNat (0 : V)) ∨
            ∃ a : V, a ∈ x ∧ rationalPos a ∧
              ∃ b : V, b ∈ y ∧ rationalPos b ∧ rationalLT p (rationalMul a b))) :=
    Language.Definable.all hBody
  have hEq : (fun z x y : V ↦ z = realMulNonneg x y) =
      (fun z x y : V ↦ ∀ p : V, p ∈ z ↔
        p ∈ (rationals : V) ∧
          (rationalLT p (rationalOfNat (0 : V)) ∨
            ∃ a : V, a ∈ x ∧ rationalPos a ∧
              ∃ b : V, b ∈ y ∧ rationalPos b ∧ rationalLT p (rationalMul a b))) := by
    funext z x y
    exact propext <| by
      constructor
      · intro hz p
        rw [hz]
        exact mem_realMulNonneg_iff (V := V) (p := p) (x := x) (y := y)
      · intro hz
        ext p
        exact (hz p).trans
          (mem_realMulNonneg_iff (V := V) (p := p) (x := x) (y := y)).symm
  show ℒₛₑₜ-relation₃[V] (fun z x y : V ↦ z = realMulNonneg x y)
  exact hEq ▸ hRdef

instance realMul.definable : ℒₛₑₜ-function₂[V] realMul := by
  letI : ℒₛₑₜ-function₂[V] realMulNonneg := realMulNonneg.definable
  letI : ℒₛₑₜ-function₁[V] realNeg := realNeg.definable
  have hR : ℒₛₑₜ-relation₃[V] (fun z x y : V ↦
      (realLE realZero x ∧ realLE realZero y ∧ z = realMulNonneg x y) ∨
      (realLE realZero x ∧ ¬ realLE realZero y ∧
        z = realNeg (realMulNonneg x (realNeg y))) ∨
      (¬ realLE realZero x ∧ realLE realZero y ∧
        z = realNeg (realMulNonneg (realNeg x) y)) ∨
      (¬ realLE realZero x ∧ ¬ realLE realZero y ∧
        z = realMulNonneg (realNeg x) (realNeg y))) := by
    definability
  have hEq : (fun z x y : V ↦ z = realMul x y) =
      (fun z x y : V ↦
        (realLE realZero x ∧ realLE realZero y ∧ z = realMulNonneg x y) ∨
        (realLE realZero x ∧ ¬ realLE realZero y ∧
          z = realNeg (realMulNonneg x (realNeg y))) ∨
        (¬ realLE realZero x ∧ realLE realZero y ∧
          z = realNeg (realMulNonneg (realNeg x) y)) ∨
        (¬ realLE realZero x ∧ ¬ realLE realZero y ∧
          z = realMulNonneg (realNeg x) (realNeg y))) := by
    funext z x y
    exact propext <| by
      by_cases hx0 : realLE realZero x
      · by_cases hy0 : realLE realZero y
        · simp [realMul, hx0, hy0]
        · simp [realMul, hx0, hy0]
      · by_cases hy0 : realLE realZero y
        · simp [realMul, hx0, hy0]
        · simp [realMul, hx0, hy0]
  show ℒₛₑₜ-relation₃[V] (fun z x y : V ↦ z = realMul x y)
  exact hEq ▸ hR

noncomputable def realHalf : V :=
  realOfRational (rationalHalf : V)

lemma realHalf_pos : realLT realZero (realHalf : V) := by
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have hHalfRat : (rationalHalf : V) ∈ (rationals : V) :=
    rationalHalf_mem_rationals (V := V)
  have h0Half : rationalLT (rationalOfNat (0 : V)) (rationalHalf : V) :=
    (rationalPos_iff_zero_lt (V := V) hHalfRat).1 (rationalHalf_pos (V := V))
  simpa [realZero, realHalf] using
    (realOfRational_lt_iff (V := V) h0Rat hHalfRat).2 h0Half

lemma realHalf_add_self : realAdd (realHalf : V) (realHalf : V) = realOne := by
  rw [realHalf, realOne]
  rw [realAdd_realOfRational (V := V)
    (rationalHalf_mem_rationals (V := V))
    (rationalHalf_mem_rationals (V := V))]
  rw [rationalHalf_add_self (V := V)]

lemma realAdd_add_right_neg {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd (realAdd x y) (realNeg y) = x := by
  have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  calc
    realAdd (realAdd x y) (realNeg y)
        = realAdd x (realAdd y (realNeg y)) := by
            rw [realAdd_assoc (V := V) hx hy hnegy]
    _ = realAdd x realZero := by
            rw [realAdd_right_neg (V := V) hy]
    _ = x := by
            rw [realAdd_zero_right (V := V) hx]

lemma realAdd_add_left_neg {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd (realAdd x y) (realNeg x) = y := by
  calc
    realAdd (realAdd x y) (realNeg x)
        = realAdd (realAdd y x) (realNeg x) := by
            rw [realAdd_comm (V := V) hx hy]
    _ = y := realAdd_add_right_neg (V := V) hy hx

lemma realAdd_neg_add_right {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd (realAdd x (realNeg y)) y = x := by
  have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  calc
    realAdd (realAdd x (realNeg y)) y
        = realAdd x (realAdd (realNeg y) y) := by
            rw [realAdd_assoc (V := V) hx hnegy hy]
    _ = realAdd x realZero := by
            rw [realAdd_left_neg (V := V) hy]
    _ = x := by
            rw [realAdd_zero_right (V := V) hx]

lemma realMul_half_add_self {x : V} (hx : x ∈ (reals : V)) :
    realAdd (realMul x (realHalf : V)) (realMul x (realHalf : V)) = x := by
  have hhalf : (realHalf : V) ∈ (reals : V) := realHalf_pos (V := V) |>.2.1
  calc
    realAdd (realMul x (realHalf : V)) (realMul x (realHalf : V))
        = realMul x (realAdd (realHalf : V) (realHalf : V)) := by
            rw [realMul_distrib_right (V := V) hx hhalf hhalf]
    _ = realMul x realOne := by
            rw [realHalf_add_self (V := V)]
    _ = x := by
            rw [realMul_one_right (V := V) hx]

lemma realMul_half_lt_self {x : V} (hxPos : realLT realZero x) :
    realLT (realMul x (realHalf : V)) x := by
  let h : V := realMul x (realHalf : V)
  have hx : x ∈ (reals : V) := hxPos.2.1
  have hhalf : (realHalf : V) ∈ (reals : V) := realHalf_pos (V := V) |>.2.1
  have hh : h ∈ (reals : V) := by
    dsimp [h]
    exact realMul_mem_reals (V := V) hx hhalf
  have hlt : realLT (realAdd realZero h) (realAdd h h) := by
    exact realLT_add_right (V := V) (by simpa [h] using realMul_pos (V := V) hxPos (realHalf_pos (V := V))) hh
  simpa [h, realAdd_zero_left (V := V) hh, realMul_half_add_self (V := V) hx] using hlt

lemma realLT_of_realAbs_add_neg_lt_right {x y ε : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hε : ε ∈ (reals : V))
    (habs : realLT (realAbs (realAdd x (realNeg y))) ε) :
    realLT x (realAdd y ε) := by
  have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  have hdiff : realAdd x (realNeg y) ∈ (reals : V) :=
    realAdd_mem_reals (V := V) hx hnegy
  have hdiff_lt : realLT (realAdd x (realNeg y)) ε :=
    realLT_of_realLE_of_realLT (V := V) (realLE_self_abs (V := V) hdiff) habs
  have h := realLT_add_right (V := V) hdiff_lt hy
  have hleft : realAdd (realAdd x (realNeg y)) y = x :=
    realAdd_neg_add_right (V := V) hx hy
  have hright : realAdd ε y = realAdd y ε :=
    realAdd_comm (V := V) hε hy
  simpa [hleft, hright] using h

lemma realLE_of_realAbs_add_neg_lt_right {x y ε : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hε : ε ∈ (reals : V))
    (habs : realLT (realAbs (realAdd x (realNeg y))) ε) :
    realLE x (realAdd y ε) :=
  realLE_of_realLT (V := V)
    (realLT_of_realAbs_add_neg_lt_right (V := V) hx hy hε habs)

lemma realAdd_neg_le_of_realAbs_add_neg_lt {x y ε : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hε : ε ∈ (reals : V))
    (habs : realLT (realAbs (realAdd x (realNeg y))) ε) :
    realLE (realAdd x (realNeg ε)) y := by
  have hnegε : realNeg ε ∈ (reals : V) := realNeg_mem_reals (V := V) hε
  have hlt := realLT_of_realAbs_add_neg_lt_right (V := V) hx hy hε habs
  have h := realLT_add_right (V := V) hlt hnegε
  have hright : realAdd (realAdd y ε) (realNeg ε) = y :=
    realAdd_add_right_neg (V := V) hy hε
  simpa [hright] using realLE_of_realLT (V := V) h

lemma realAbs_add_neg_lt_of_bounds {x y ε : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hxy : realLT (realAdd x (realNeg y)) ε)
    (hyx : realLT (realAdd y (realNeg x)) ε) :
    realLT (realAbs (realAdd x (realNeg y))) ε := by
  have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have hdiff : realAdd x (realNeg y) ∈ (reals : V) :=
    realAdd_mem_reals (V := V) hx hnegy
  by_cases h0 : realLE realZero (realAdd x (realNeg y))
  · simpa [realAbs_eq_self_of_nonneg (V := V) h0] using hxy
  · have hnegdiff :
        realNeg (realAdd x (realNeg y)) = realAdd y (realNeg x) := by
      calc
        realNeg (realAdd x (realNeg y))
            = realAdd (realNeg x) (realNeg (realNeg y)) := by
                rw [realNeg_add (V := V) hx hnegy]
        _ = realAdd (realNeg x) y := by
                rw [realNeg_neg (V := V) hy]
        _ = realAdd y (realNeg x) := by
                rw [realAdd_comm (V := V) hnegx hy]
    simpa [realAbs_eq_neg_of_not_nonneg (V := V) h0, hnegdiff] using hyx

lemma realAdd_self_lt_of_lt_mul_half {x y : V}
    (hyPos : realLT realZero y)
    (hxy : realLT x (realMul y (realHalf : V))) :
    realLT (realAdd x x) y := by
  let yh : V := realMul y (realHalf : V)
  have hx : x ∈ (reals : V) := hxy.1
  have hy : y ∈ (reals : V) := hyPos.2.1
  have hhalf : (realHalf : V) ∈ (reals : V) := realHalf_pos (V := V) |>.2.1
  have hyh : yh ∈ (reals : V) := by
    dsimp [yh]
    exact realMul_mem_reals (V := V) hy hhalf
  have h₁ : realLT (realAdd x x) (realAdd yh x) := by
    dsimp [yh]
    exact realLT_add_right (V := V) hxy hx
  have h₂ : realLT (realAdd yh x) (realAdd yh yh) := by
    dsimp [yh]
    exact realLT_add_left (V := V) hyh hxy
  have hsum : realAdd yh yh = y := by
    calc
      realAdd yh yh
          = realMul y (realAdd (realHalf : V) (realHalf : V)) := by
              dsimp [yh]
              rw [realMul_distrib_right (V := V) hy hhalf hhalf]
      _ = realMul y realOne := by
              rw [realHalf_add_self (V := V)]
      _ = y := by
              rw [realMul_one_right (V := V) hy]
  simpa [hsum] using realLT_trans (V := V) h₁ h₂

lemma realOfRational_pos_of_rationalPos {q : V} (hqPos : rationalPos q) :
    realLT realZero (realOfRational q) := by
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have hqRat : q ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hqPos
  have h0q : rationalLT (rationalOfNat (0 : V)) q :=
    (rationalPos_iff_zero_lt (V := V) hqRat).1 hqPos
  simpa [realZero] using
    (realOfRational_lt_iff (V := V) h0Rat hqRat).2 h0q

lemma rationalOfNat_pos_of_mem_ω_ne_zero {n : V}
    (hnω : n ∈ (ω : V)) (hn0 : n ≠ (0 : V)) :
    rationalPos (rationalOfNat n) := by
  have hnRat : rationalOfNat n ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) hnω
  have h01 : rationalLT (rationalOfNat (0 : V)) (rationalOfNat (1 : V)) := by
    simpa using rationalOfNat_lt_succ (V := V) zero_mem_ω
  have h1n : rationalLE (rationalOfNat (1 : V)) (rationalOfNat n) :=
    (rationalOfNat_le_iff (V := V) one_mem_ω hnω).2
      (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0)
  exact (rationalPos_iff_zero_lt (V := V) hnRat).2
    (rationalLT_of_rationalLT_of_rationalLE (V := V) h01 h1n)

lemma rationalMul_inverse_unique {x y z : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) (hz : z ∈ (rationals : V))
    (hxy : rationalMul x y = rationalOfNat (1 : V))
    (hxz : rationalMul x z = rationalOfNat (1 : V)) :
    y = z := by
  calc
    y = rationalMul (rationalOfNat (1 : V)) y := by
          rw [rationalMul_one_left (V := V) hy]
    _ = rationalMul (rationalMul x z) y := by
          rw [hxz]
    _ = rationalMul (rationalMul z x) y := by
          rw [rationalMul_comm (V := V) hx hz]
    _ = rationalMul z (rationalMul x y) := by
          rw [rationalMul_assoc (V := V) hz hx hy]
    _ = rationalMul z (rationalOfNat (1 : V)) := by
          rw [hxy]
    _ = z := by
          rw [rationalMul_one_right (V := V) hz]

/-- The open ball of radius `ε` around `x` for a set-valued metric `d` on `X`. -/
noncomputable def metricBall (d X x ε : V) : V :=
  {y ∈ X ; realLT (d ‘ ⟨x, y⟩ₖ) ε}

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricBall_eq_iff {B d X x ε : V} :
    B = metricBall d X x ε ↔
      ∀ y, y ∈ B ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε := by
  constructor
  · intro h y
    simp [h, metricBall]
  · intro h
    ext y
    exact (h y).trans <| by simp [metricBall]

instance metricBall_eq_definable :
    ℒₛₑₜ-relation₅[V] (fun B d X x ε ↦ B = metricBall d X x ε) := by
  let R : V → V → V → V → V → Prop := fun B d X x ε ↦
    ∀ y, y ∈ B ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε
  have hR : ℒₛₑₜ-relation₅[V] R := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    show ℒₛₑₜ-relation₅[V] (fun B d X x ε ↦
      ∀ y, y ∈ B ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε)
    definability
  have hEq : (fun B d X x ε ↦ B = metricBall d X x ε) = R := by
    funext B d X x ε
    exact propext metricBall_eq_iff
  exact hEq ▸ hR

instance metricBall.definable : ℒₛₑₜ-function₄[V] metricBall :=
  metricBall_eq_definable

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_metricBall_iff {d X x ε y : V} :
    y ∈ metricBall d X x ε ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε := by
  simp [metricBall]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricBall_subset (d X x ε : V) :
    metricBall d X x ε ⊆ X := by
  intro y hy
  exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := ε) (y := y)).mp hy |>.1

/-- The family of positive-radius open balls for a set-valued metric on `X`. -/
noncomputable def metricBasis (d X : V) : V :=
  {B ∈ ℘ X ;
    ∃ x : V, x ∈ X ∧ ∃ ε : V, realLT realZero ε ∧
      ∀ y : V, y ∈ B ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε}

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricBasis_eq_iff {B d X : V} :
    B = metricBasis d X ↔
      ∀ U, U ∈ B ↔
        U ⊆ X ∧
          ∃ x : V, x ∈ X ∧ ∃ ε : V, realLT realZero ε ∧
            ∀ y : V, y ∈ U ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε := by
  constructor
  · intro h U
    rw [h, metricBasis]
    simp [mem_power_iff]
  · intro h
    ext U
    constructor
    · intro hU
      rw [metricBasis]
      rcases (h U).mp hU with ⟨hUsub, x, hx, ε, hε, hUiff⟩
      exact mem_sep_iff.mpr ⟨mem_power_iff.mpr hUsub, x, hx, ε, hε, hUiff⟩
    · intro hU
      rw [metricBasis] at hU
      rcases mem_sep_iff.mp hU with ⟨hUsub, x, hx, ε, hε, hUiff⟩
      refine (h U).2 ?_
      exact ⟨mem_power_iff.mp hUsub, x, hx, ε, hε, hUiff⟩

instance metricBasis_eq_definable :
    ℒₛₑₜ-relation₃[V] (fun B d X ↦ B = metricBasis d X) := by
  let R : V → V → V → Prop := fun B d X ↦
    ∀ U, U ∈ B ↔
      U ⊆ X ∧
        ∃ x : V, x ∈ X ∧ ∃ ε : V, realLT realZero ε ∧
          ∀ y : V, y ∈ U ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε
  have hR : ℒₛₑₜ-relation₃[V] R := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    show ℒₛₑₜ-relation₃[V] (fun B d X ↦
      ∀ U, U ∈ B ↔
        U ⊆ X ∧
          ∃ x : V, x ∈ X ∧ ∃ ε : V, realLT realZero ε ∧
            ∀ y : V, y ∈ U ↔ y ∈ X ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε)
    definability
  have hEq : (fun B d X ↦ B = metricBasis d X) = R := by
    funext B d X
    exact propext metricBasis_eq_iff
  exact hEq ▸ hR

instance metricBasis.definable : ℒₛₑₜ-function₂[V] metricBasis :=
  metricBasis_eq_definable

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_metricBasis_iff {d X U : V} :
    U ∈ metricBasis d X ↔
      U ⊆ X ∧ ∃ x : V, x ∈ X ∧ ∃ ε : V, realLT realZero ε ∧
        U = metricBall d X x ε := by
  constructor
  · intro hU
    rw [metricBasis] at hU
    rcases mem_sep_iff.mp hU with ⟨hUsub, x, hx, ε, hε, hUiff⟩
    refine ⟨mem_power_iff.mp hUsub, x, hx, ε, hε, ?_⟩
    ext y
    exact (hUiff y).trans
      (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := ε) (y := y)).symm
  · intro hU
    rcases hU with ⟨hUsub, x, hx, ε, hε, hUeq⟩
    rw [metricBasis]
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr hUsub, x, hx, ε, hε, ?_⟩
    intro y
    rw [hUeq]
    exact mem_metricBall_iff (d := d) (X := X) (x := x) (ε := ε) (y := y)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricBall_mem_basis {d X x ε : V} (hx : x ∈ X) (hε : realLT realZero ε) :
    metricBall d X x ε ∈ metricBasis d X := by
  refine (mem_metricBasis_iff (d := d) (X := X) (U := metricBall d X x ε)).2 ?_
  exact ⟨metricBall_subset d X x ε, x, hx, ε, hε, rfl⟩

/-- Positive open balls refine intersections of positive open balls. -/
def HasMetricBallBasis (d X : V) : Prop :=
  ∀ a : V, a ∈ X → ∀ ε : V, realLT realZero ε →
  ∀ b : V, b ∈ X → ∀ δ : V, realLT realZero δ →
  ∀ x : V, x ∈ X →
    realLT (d ‘ ⟨a, x⟩ₖ) ε →
    realLT (d ‘ ⟨b, x⟩ₖ) δ →
    ∃ η : V, realLT realZero η ∧
      ∀ y : V, y ∈ X → realLT (d ‘ ⟨x, y⟩ₖ) η →
        realLT (d ‘ ⟨a, y⟩ₖ) ε ∧ realLT (d ‘ ⟨b, y⟩ₖ) δ

instance HasMetricBallBasis.definable : ℒₛₑₜ-relation[V] HasMetricBallBasis := by
  letI : ℒₛₑₜ-function₂[V] value := value.definable
  change ℒₛₑₜ-relation[V] (fun d X ↦
    ∀ a : V, a ∈ X → ∀ ε : V, realLT realZero ε →
    ∀ b : V, b ∈ X → ∀ δ : V, realLT realZero δ →
    ∀ x : V, x ∈ X →
      realLT (d ‘ ⟨a, x⟩ₖ) ε →
      realLT (d ‘ ⟨b, x⟩ₖ) δ →
      ∃ η : V, realLT realZero η ∧
        ∀ y : V, y ∈ X → realLT (d ‘ ⟨x, y⟩ₖ) η →
          realLT (d ‘ ⟨a, y⟩ₖ) ε ∧ realLT (d ‘ ⟨b, y⟩ₖ) δ)
  definability

/-- A metric on `X`, written as a function from `X × X` to the reals. -/
def IsMetricOn (d X : V) : Prop :=
  d ∈ (reals : V) ^ (X ×ˢ X) ∧
  (∀ x : V, x ∈ X → d ‘ ⟨x, x⟩ₖ = realZero) ∧
  (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → d ‘ ⟨x, y⟩ₖ = d ‘ ⟨y, x⟩ₖ) ∧
  (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → d ‘ ⟨x, y⟩ₖ = realZero → x = y) ∧
  (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → realLE realZero (d ‘ ⟨x, y⟩ₖ)) ∧
  (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → ∀ z : V, z ∈ X →
    realLE (d ‘ ⟨x, z⟩ₖ) (realAdd (d ‘ ⟨x, y⟩ₖ) (d ‘ ⟨y, z⟩ₖ)))

instance IsMetricOn.definable : ℒₛₑₜ-relation[V] IsMetricOn := by
  letI : ℒₛₑₜ-function₂[V] value := value.definable
  change ℒₛₑₜ-relation[V] (fun d X ↦
    d ∈ (reals : V) ^ (X ×ˢ X) ∧
    (∀ x : V, x ∈ X → d ‘ ⟨x, x⟩ₖ = realZero) ∧
    (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → d ‘ ⟨x, y⟩ₖ = d ‘ ⟨y, x⟩ₖ) ∧
    (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → d ‘ ⟨x, y⟩ₖ = realZero → x = y) ∧
    (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → realLE realZero (d ‘ ⟨x, y⟩ₖ)) ∧
    (∀ x : V, x ∈ X → ∀ y : V, y ∈ X → ∀ z : V, z ∈ X →
      realLE (d ‘ ⟨x, z⟩ₖ) (realAdd (d ‘ ⟨x, y⟩ₖ) (d ‘ ⟨y, z⟩ₖ))))
  definability

namespace IsMetricOn

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_function {d X : V} (h : IsMetricOn d X) :
    d ∈ (reals : V) ^ (X ×ˢ X) := h.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma value_mem_reals {d X x y : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hy : y ∈ X) :
    d ‘ ⟨x, y⟩ₖ ∈ (reals : V) := by
  have hxy : ⟨x, y⟩ₖ ∈ X ×ˢ X := by
    simpa [kpair_mem_iff] using And.intro hx hy
  exact range_subset_of_mem_function h.mem_function _
    (SetTheory.value_mem_range h.mem_function hxy)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma zero {d X : V} (h : IsMetricOn d X) :
    ∀ x : V, x ∈ X → d ‘ ⟨x, x⟩ₖ = realZero := h.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma symmetry {d X : V} (h : IsMetricOn d X) :
    ∀ x : V, x ∈ X → ∀ y : V, y ∈ X → d ‘ ⟨x, y⟩ₖ = d ‘ ⟨y, x⟩ₖ :=
  h.2.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma eq_of_zero {d X : V} (h : IsMetricOn d X) :
    ∀ x : V, x ∈ X → ∀ y : V, y ∈ X → d ‘ ⟨x, y⟩ₖ = realZero → x = y :=
  h.2.2.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma nonneg {d X : V} (h : IsMetricOn d X) :
    ∀ x : V, x ∈ X → ∀ y : V, y ∈ X → realLE realZero (d ‘ ⟨x, y⟩ₖ) :=
  h.2.2.2.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma triangle {d X : V} (h : IsMetricOn d X) :
    ∀ x : V, x ∈ X → ∀ y : V, y ∈ X → ∀ z : V, z ∈ X →
      realLE (d ‘ ⟨x, z⟩ₖ) (realAdd (d ‘ ⟨x, y⟩ₖ) (d ‘ ⟨y, z⟩ₖ)) :=
  h.2.2.2.2.2

lemma metricBall_subset_of_radius_le_sub {d X a x ε η : V} (h : IsMetricOn d X)
    (ha : a ∈ X) (hx : x ∈ X)
    (hax : realLT (d ‘ ⟨a, x⟩ₖ) ε)
    (hηle : realLE η (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ)))) :
    metricBall d X x η ⊆ metricBall d X a ε := by
  intro y hyBall
  rcases (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := η) (y := y)).mp hyBall with
    ⟨hy, hxy⟩
  have hdax : d ‘ ⟨a, x⟩ₖ ∈ (reals : V) := h.value_mem_reals ha hx
  have hε : ε ∈ (reals : V) := hax.2.1
  have hnegdax : realNeg (d ‘ ⟨a, x⟩ₖ) ∈ (reals : V) :=
    realNeg_mem_reals (V := V) hdax
  have htriangle :
      realLE (d ‘ ⟨a, y⟩ₖ)
        (realAdd (d ‘ ⟨a, x⟩ₖ) (d ‘ ⟨x, y⟩ₖ)) :=
    h.triangle a ha x hx y hy
  have hsum_lt :
      realLT (realAdd (d ‘ ⟨a, x⟩ₖ) (d ‘ ⟨x, y⟩ₖ))
        (realAdd (d ‘ ⟨a, x⟩ₖ) η) :=
    realLT_add_left (V := V) hdax hxy
  have hday_lt_sum :
      realLT (d ‘ ⟨a, y⟩ₖ) (realAdd (d ‘ ⟨a, x⟩ₖ) η) :=
    realLT_of_realLE_of_realLT (V := V) htriangle hsum_lt
  have hηle' :
      realLE (realAdd (d ‘ ⟨a, x⟩ₖ) η)
        (realAdd (d ‘ ⟨a, x⟩ₖ)
          (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ)))) :=
    realLE_add_left (V := V) hdax hηle
  have hsub_eq :
      realAdd (d ‘ ⟨a, x⟩ₖ)
        (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))) = ε := by
    calc
      realAdd (d ‘ ⟨a, x⟩ₖ)
          (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ)))
          = realAdd (realAdd (d ‘ ⟨a, x⟩ₖ) ε)
              (realNeg (d ‘ ⟨a, x⟩ₖ)) := by
              rw [← realAdd_assoc (V := V) hdax hε hnegdax]
      _ = realAdd (realAdd ε (d ‘ ⟨a, x⟩ₖ))
              (realNeg (d ‘ ⟨a, x⟩ₖ)) := by
              rw [realAdd_comm (V := V) hdax hε]
      _ = realAdd ε
              (realAdd (d ‘ ⟨a, x⟩ₖ) (realNeg (d ‘ ⟨a, x⟩ₖ))) := by
              rw [realAdd_assoc (V := V) hε hdax hnegdax]
      _ = realAdd ε realZero := by
              rw [realAdd_right_neg (V := V) hdax]
      _ = ε := by
              rw [realAdd_zero_right (V := V) hε]
  have hsum_le_ε : realLE (realAdd (d ‘ ⟨a, x⟩ₖ) η) ε := by
    simpa [hsub_eq] using hηle'
  have hay : realLT (d ‘ ⟨a, y⟩ₖ) ε :=
    realLT_of_realLT_of_realLE (V := V) hday_lt_sum hsum_le_ε
  exact (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := y)).2
    ⟨hy, hay⟩

lemma ball_refine {d X : V} (h : IsMetricOn d X) :
    HasMetricBallBasis d X := by
  intro a ha ε hε b hb δ hδ x hx hax hbx
  let marginA : V := realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))
  let marginB : V := realAdd δ (realNeg (d ‘ ⟨b, x⟩ₖ))
  have hdax : d ‘ ⟨a, x⟩ₖ ∈ (reals : V) := h.value_mem_reals ha hx
  have hdbx : d ‘ ⟨b, x⟩ₖ ∈ (reals : V) := h.value_mem_reals hb hx
  have hmarginApos : realLT realZero marginA := by
    dsimp [marginA]
    exact (realLT_iff_realZero_LT_add_neg (V := V) hdax hε.2.1).1 hax
  have hmarginBpos : realLT realZero marginB := by
    dsimp [marginB]
    exact (realLT_iff_realZero_LT_add_neg (V := V) hdbx hδ.2.1).1 hbx
  by_cases hAB : realLE marginA marginB
  · refine ⟨marginA, hmarginApos, ?_⟩
    intro y hy hxy
    have hyBall : y ∈ metricBall d X x marginA :=
      (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := marginA) (y := y)).2
        ⟨hy, hxy⟩
    have hAA : realLE marginA (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))) := by
      dsimp [marginA]
      exact realLE_refl (V := V) hmarginApos.2.1
    have hBA : realLE marginA (realAdd δ (realNeg (d ‘ ⟨b, x⟩ₖ))) := by
      dsimp [marginB] at hAB
      exact hAB
    have hayBall : y ∈ metricBall d X a ε :=
      h.metricBall_subset_of_radius_le_sub ha hx hax hAA y hyBall
    have hbyBall : y ∈ metricBall d X b δ :=
      h.metricBall_subset_of_radius_le_sub hb hx hbx hBA y hyBall
    exact ⟨
      (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := y)).mp hayBall |>.2,
      (mem_metricBall_iff (d := d) (X := X) (x := b) (ε := δ) (y := y)).mp hbyBall |>.2⟩
  · have hBA : realLE marginB marginA := by
      rcases realLE_total (V := V) hmarginBpos.2.1 hmarginApos.2.1 with hBA | hAB'
      · exact hBA
      · exact False.elim (hAB hAB')
    refine ⟨marginB, hmarginBpos, ?_⟩
    intro y hy hxy
    have hyBall : y ∈ metricBall d X x marginB :=
      (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := marginB) (y := y)).2
        ⟨hy, hxy⟩
    have hAB' : realLE marginB (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))) := by
      dsimp [marginA] at hBA
      exact hBA
    have hBB : realLE marginB (realAdd δ (realNeg (d ‘ ⟨b, x⟩ₖ))) := by
      dsimp [marginB]
      exact realLE_refl (V := V) hmarginBpos.2.1
    have hayBall : y ∈ metricBall d X a ε :=
      h.metricBall_subset_of_radius_le_sub ha hx hax hAB' y hyBall
    have hbyBall : y ∈ metricBall d X b δ :=
      h.metricBall_subset_of_radius_le_sub hb hx hbx hBB y hyBall
    exact ⟨
      (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := y)).mp hayBall |>.2,
      (mem_metricBall_iff (d := d) (X := X) (x := b) (ε := δ) (y := y)).mp hbyBall |>.2⟩

lemma metricBasis_isBasis {d X : V} (h : IsMetricOn d X) :
    IsBasisOn (metricBasis d X) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact mem_power_iff.mpr <|
      (mem_metricBasis_iff (d := d) (X := X) (U := U)).mp hU |>.1
  · intro x hx
    refine ⟨metricBall d X x realOne, metricBall_mem_basis (d := d) hx realZero_lt_realOne, ?_⟩
    exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := realOne) (y := x)).2
      ⟨hx, by simpa [h.zero x hx] using realZero_lt_realOne⟩
  · intro U hU W hW x hx
    rcases (mem_metricBasis_iff (d := d) (X := X) (U := U)).mp hU with
      ⟨_hUsub, a, ha, ε, hε, hUeq⟩
    rcases (mem_metricBasis_iff (d := d) (X := X) (U := W)).mp hW with
      ⟨_hWsub, b, hb, δ, hδ, hWeq⟩
    have hxU : x ∈ metricBall d X a ε := by
      simpa [hUeq] using (mem_inter_iff.mp hx).1
    have hxW : x ∈ metricBall d X b δ := by
      simpa [hWeq] using (mem_inter_iff.mp hx).2
    rcases (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := x)).mp hxU with
      ⟨hxX, hax⟩
    have hbx : realLT (d ‘ ⟨b, x⟩ₖ) δ :=
      (mem_metricBall_iff (d := d) (X := X) (x := b) (ε := δ) (y := x)).mp hxW |>.2
    rcases h.ball_refine a ha ε hε b hb δ hδ x hxX hax hbx with ⟨η, hη, hηsub⟩
    refine ⟨metricBall d X x η, metricBall_mem_basis (d := d) hxX hη, ?_, ?_⟩
    · exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := η) (y := x)).2
        ⟨hxX, by simpa [h.zero x hxX] using hη⟩
    · intro y hy
      rcases (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := η) (y := y)).mp hy with
        ⟨hyX, hxy⟩
      rcases hηsub y hyX hxy with ⟨hay, hby⟩
      refine mem_inter_iff.mpr ⟨?_, ?_⟩
      · rw [hUeq]
        exact (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := y)).2
          ⟨hyX, hay⟩
      · rw [hWeq]
        exact (mem_metricBall_iff (d := d) (X := X) (x := b) (ε := δ) (y := y)).2
          ⟨hyX, hby⟩

end IsMetricOn

/-- The topology generated by the positive-radius balls of a metric. -/
noncomputable def metricTopology (d X : V) : V :=
  basisTopology (metricBasis d X) X

instance metricTopology.definable : ℒₛₑₜ-function₂[V] metricTopology := by
  change ℒₛₑₜ-function₂[V] (fun d X ↦ basisTopology (metricBasis d X) X)
  definability

lemma metricTopology_isTopology {d X : V} (h : IsMetricOn d X) :
    IsTopologyOn (metricTopology d X) X := by
  simpa [metricTopology] using h.metricBasis_isBasis.basisTopology_isTopology

/-- The topological space induced by a metric on `X`. -/
noncomputable def metricTopologicalSpace (d X : V) : V :=
  Topology.mk X (metricTopology d X)

instance metricTopologicalSpace.definable : ℒₛₑₜ-function₂[V] metricTopologicalSpace := by
  change ℒₛₑₜ-function₂[V] (fun d X ↦ Topology.mk X (metricTopology d X))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma space_metricTopologicalSpace (d X : V) :
    Topology.space (metricTopologicalSpace d X) = X := by
  simp [metricTopologicalSpace]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma topology_metricTopologicalSpace (d X : V) :
    Topology.topology (metricTopologicalSpace d X) = metricTopology d X := by
  simp [metricTopologicalSpace]

lemma metricTopologicalSpace_isTopologicalSpace {d X : V} (h : IsMetricOn d X) :
    IsTopologicalSpace (metricTopologicalSpace d X) := by
  show IsTopologyOn (Topology.topology (metricTopologicalSpace d X))
    (Topology.space (metricTopologicalSpace d X))
  simpa [metricTopologicalSpace] using metricTopology_isTopology (V := V) h

lemma metricTopologicalSpace_isHausdorff {d X : V} (h : IsMetricOn d X) :
    IsHausdorff (metricTopologicalSpace d X) := by
  intro x hx y hy hxy
  have hxX : x ∈ X := by simpa using hx
  have hyX : y ∈ X := by simpa using hy
  let dist : V := d ‘ ⟨x, y⟩ₖ
  let r : V := realMul dist (realHalf : V)
  let U : V := metricBall d X x r
  let W : V := metricBall d X y r
  have hdist : dist ∈ (reals : V) := by
    dsimp [dist]
    exact h.value_mem_reals hxX hyX
  have hdistNe : realZero ≠ dist := by
    intro hzero
    apply hxy
    exact h.eq_of_zero x hxX y hyX (by
      dsimp [dist] at hzero
      exact hzero.symm)
  have hdistPos : realLT realZero dist := by
    have hnonneg : realLE realZero dist := by
      dsimp [dist]
      exact h.nonneg x hxX y hyX
    exact realLT_of_realLE_of_ne (V := V) hnonneg hdistNe
  have hrPos : realLT realZero r := by
    dsimp [r]
    exact realMul_pos (V := V) hdistPos (realHalf_pos (V := V))
  have hUopen : U ∈ Topology.topology (metricTopologicalSpace d X) := by
    dsimp [U]
    rw [topology_metricTopologicalSpace, metricTopology]
    exact h.metricBasis_isBasis.mem_basisTopology
      (metricBall_mem_basis (d := d) hxX hrPos)
  have hWopen : W ∈ Topology.topology (metricTopologicalSpace d X) := by
    dsimp [W]
    rw [topology_metricTopologicalSpace, metricTopology]
    exact h.metricBasis_isBasis.mem_basisTopology
      (metricBall_mem_basis (d := d) hyX hrPos)
  have hxU : x ∈ U := by
    dsimp [U]
    exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := r) (y := x)).2
      ⟨hxX, by simpa [h.zero x hxX] using hrPos⟩
  have hyW : y ∈ W := by
    dsimp [W]
    exact (mem_metricBall_iff (d := d) (X := X) (x := y) (ε := r) (y := y)).2
      ⟨hyX, by simpa [h.zero y hyX] using hrPos⟩
  have hdisjoint : U ∩ W = ∅ := by
    apply subset_empty_iff_eq_empty.mp
    intro z hz
    rcases mem_inter_iff.mp hz with ⟨hzU, hzW⟩
    have hzUball : z ∈ metricBall d X x r := by
      simpa [U] using hzU
    have hzWball : z ∈ metricBall d X y r := by
      simpa [W] using hzW
    rcases (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := r) (y := z)).mp
        hzUball with ⟨hzX, hxz⟩
    rcases (mem_metricBall_iff (d := d) (X := X) (x := y) (ε := r) (y := z)).mp
        hzWball with ⟨_hzX, hyz⟩
    have hzy : realLT (d ‘ ⟨z, y⟩ₖ) r := by
      simpa [h.symmetry y hyX z hzX] using hyz
    have hdzy : d ‘ ⟨z, y⟩ₖ ∈ (reals : V) :=
      h.value_mem_reals hzX hyX
    have hsumLt :
        realLT (realAdd (d ‘ ⟨x, z⟩ₖ) (d ‘ ⟨z, y⟩ₖ)) (realAdd r r) := by
      have h₁ :
          realLT (realAdd (d ‘ ⟨x, z⟩ₖ) (d ‘ ⟨z, y⟩ₖ))
            (realAdd r (d ‘ ⟨z, y⟩ₖ)) :=
        realLT_add_right (V := V) hxz hdzy
      have h₂ :
          realLT (realAdd r (d ‘ ⟨z, y⟩ₖ)) (realAdd r r) :=
        realLT_add_left (V := V) hrPos.2.1 hzy
      exact realLT_trans (V := V) h₁ h₂
    have hxyLE :
        realLE dist (realAdd (d ‘ ⟨x, z⟩ₖ) (d ‘ ⟨z, y⟩ₖ)) := by
      dsimp [dist]
      exact h.triangle x hxX z hzX y hyX
    have hdistLtRR : realLT dist (realAdd r r) :=
      realLT_of_realLE_of_realLT (V := V) hxyLE hsumLt
    have hhalf : (realHalf : V) ∈ (reals : V) :=
      realHalf_pos (V := V) |>.2.1
    have hrr_eq_dist : realAdd r r = dist := by
      dsimp [r]
      calc
        realAdd (realMul dist (realHalf : V)) (realMul dist (realHalf : V))
            = realMul dist (realAdd (realHalf : V) (realHalf : V)) := by
                rw [realMul_distrib_right (V := V) hdist hhalf hhalf]
        _ = realMul dist realOne := by
              rw [realHalf_add_self (V := V)]
        _ = dist := by
              rw [realMul_one_right (V := V) hdist]
    have hdistLtSelf : realLT dist dist := by
      simpa [hrr_eq_dist] using hdistLtRR
    exact False.elim <| ((ssubset_def (x := dist) (y := dist)).1 hdistLtSelf.2.2).2 rfl
  exact ⟨U, hUopen, hxU, W, hWopen, hyW, hdisjoint⟩

namespace IsMetricOn

lemma metricBall_open {d X x r : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hr : realLT realZero r) :
    metricBall d X x r ∈ Topology.topology (metricTopologicalSpace d X) := by
  rw [topology_metricTopologicalSpace, metricTopology]
  exact h.metricBasis_isBasis.mem_basisTopology (metricBall_mem_basis hx hr)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_metricBall_self {d X x r : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hr : realLT realZero r) : x ∈ metricBall d X x r := by
  exact mem_metricBall_iff.mpr ⟨hx, by simpa [h.zero x hx] using hr⟩

/-- Two points of a ball of radius `r` have distance strictly below `r+r`. -/
lemma distance_lt_add_radius_of_mem_ball {d X x r y z : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hy : y ∈ metricBall d X x r) (hz : z ∈ metricBall d X x r) :
    realLT (d ‘ ⟨y, z⟩ₖ) (realAdd r r) := by
  rcases mem_metricBall_iff.mp hy with ⟨hyX, hxy⟩
  rcases mem_metricBall_iff.mp hz with ⟨hzX, hxz⟩
  have hyx : realLT (d ‘ ⟨y, x⟩ₖ) r := by
    simpa [h.symmetry x hx y hyX] using hxy
  have hsum := realLT_trans
    (realLT_add_right hyx (h.value_mem_reals hx hzX))
    (realLT_add_left hyx.2.1 hxz)
  exact realLT_of_realLE_of_realLT (h.triangle y hyX x hx z hzX) hsum

/-- A closure estimate with slack, sufficient for the shrinking-tree
construction without introducing closed balls. -/
lemma closure_metricBall_subset_double {d X x r : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hr : realLT realZero r) :
    closure (metricTopologicalSpace d X) (metricBall d X x r) ⊆
      metricBall d X x (realAdd r r) := by
  let hT := metricTopologicalSpace_isTopologicalSpace h
  intro y hy
  rcases hT.mem_closure_iff.mp hy with ⟨hySpace, hyMeet⟩
  have hyX : y ∈ X := by simpa using hySpace
  rcases hyMeet (metricBall d X y r)
      (IsNeighborhood.of_open hT (h.metricBall_open hyX hr)
        (h.mem_metricBall_self hyX hr)) with ⟨z, hz⟩
  rcases mem_inter_iff.mp hz with ⟨hzy, hzx⟩
  rcases mem_metricBall_iff.mp hzy with ⟨hzX, hyz⟩
  rcases mem_metricBall_iff.mp hzx with ⟨_, hxz⟩
  have hzy' : realLT (d ‘ ⟨z, y⟩ₖ) r := by
    simpa [h.symmetry y hyX z hzX] using hyz
  have hsum := realLT_trans
    (realLT_add_right hxz (h.value_mem_reals hzX hyX))
    (realLT_add_left hr.2.1 hzy')
  exact mem_metricBall_iff.mpr ⟨hyX,
    realLT_of_realLE_of_realLT (h.triangle x hx z hzX y hyX) hsum⟩

/-- Every open neighborhood has a basis refinement whose closure stays inside
it and whose closure has arbitrarily small diameter. This works for any basis
of the metric topology, in particular a fixed countably coded basis. -/
lemma exists_basis_refinement_closure_small {d X B U x ε : V}
    (h : IsMetricOn d X) (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (hU : U ∈ Topology.topology (metricTopologicalSpace d X)) (hxU : x ∈ U)
    (hε : realLT realZero ε) :
    ∃ W ∈ B, x ∈ W ∧ closure (metricTopologicalSpace d X) W ⊆ U ∧
      ∀ y ∈ closure (metricTopologicalSpace d X) W,
        ∀ z ∈ closure (metricTopologicalSpace d X) W,
          realLT (d ‘ ⟨y, z⟩ₖ) ε := by
  have hU' : U ∈ basisTopology (metricBasis d X) X := by
    simpa [metricTopology] using hU
  rcases (mem_basisTopology_iff.mp hU').2 x hxU with ⟨O, hO, hxO, hOU⟩
  rcases mem_metricBasis_iff.mp hO with ⟨_, a, ha, R, hR, rfl⟩
  rcases mem_metricBall_iff.mp hxO with ⟨hx, hax⟩
  let margin := realAdd R (realNeg (d ‘ ⟨a, x⟩ₖ))
  have hm : realLT realZero margin :=
    (realLT_iff_realZero_LT_add_neg (h.value_mem_reals ha hx) hR.2.1).1 hax
  let halfε := realMul ε (realHalf : V)
  have hh : realLT realZero halfε := realMul_pos hε (realHalf_pos (V := V))
  let t := realMin margin halfε
  have ht : realLT realZero t := realMin_pos hm hh
  have htm : realLE t margin := realMin_le_left hm.2.1 hh.2.1
  have hth : realLE t halfε := realMin_le_right hm.2.1 hh.2.1
  let r := realMul t (realHalf : V)
  have hr : realLT realZero r := realMul_pos ht (realHalf_pos (V := V))
  have hrr : realAdd r r = t := realMul_half_add_self ht.2.1
  have htt : realLE (realAdd t t) ε := by
    have h₁ := realLE_add_right hth ht.2.1
    have h₂ := realLE_add_left hh.2.1 hth
    have hsum := realLE_trans h₁ h₂
    have heq : realAdd halfε halfε = ε := realMul_half_add_self hε.2.1
    simpa [heq] using hsum
  rcases hB.exists_subset_of_open (h.metricBall_open hx hr)
      (h.mem_metricBall_self hx hr) with ⟨W, hWB, hxW, hWball⟩
  have hCW : closure (metricTopologicalSpace d X) W ⊆ metricBall d X x t := by
    intro y hy
    have hy' := h.closure_metricBall_subset_double hx hr y
      ((metricTopologicalSpace_isTopologicalSpace h).closure_mono hWball y hy)
    simpa [hrr] using hy'
  refine ⟨W, hWB, hxW, ?_, ?_⟩
  · intro y hy
    exact hOU y (h.metricBall_subset_of_radius_le_sub ha hx hax htm y (hCW y hy))
  · intro y hy z hz
    exact realLT_of_realLT_of_realLE
      (h.distance_lt_add_radius_of_mem_ball hx (hCW y hy) (hCW z hz)) htt

end IsMetricOn

/-- Perfect sets admit arbitrarily small basis splits with disjoint closures.
All witnesses here are finite existential witnesses; the least-code selector
can subsequently make the split canonical. -/
lemma IsPerfect.exists_disjoint_small_closure_basis_subsets
    {d X A B U ε : V} (h : IsMetricOn d X)
    (hA : IsPerfect (metricTopologicalSpace d X) A)
    (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (hU : U ∈ Topology.topology (metricTopologicalSpace d X))
    (hUA : IsNonempty (U ∩ A)) (hε : realLT realZero ε) :
    ∃ P ∈ B, ∃ Q ∈ B,
      IsNonempty (P ∩ A) ∧ IsNonempty (Q ∩ A) ∧
      closure (metricTopologicalSpace d X) P ⊆ U ∧
      closure (metricTopologicalSpace d X) Q ⊆ U ∧
      closure (metricTopologicalSpace d X) P ∩
        closure (metricTopologicalSpace d X) Q = ∅ ∧
      (∀ y ∈ closure (metricTopologicalSpace d X) P,
        ∀ z ∈ closure (metricTopologicalSpace d X) P, realLT (d ‘ ⟨y, z⟩ₖ) ε) ∧
      (∀ y ∈ closure (metricTopologicalSpace d X) Q,
        ∀ z ∈ closure (metricTopologicalSpace d X) Q, realLT (d ‘ ⟨y, z⟩ₖ) ε) := by
  let hT := metricTopologicalSpace_isTopologicalSpace h
  rcases hA.exists_disjoint_open_subsets hT (metricTopologicalSpace_isHausdorff h)
      hU hUA with ⟨O, W, hO, hW, hOU, hWU, hOA, hWA, hOW⟩
  rcases hOA with ⟨x, hx⟩
  rcases hWA with ⟨y, hy⟩
  rcases h.exists_basis_refinement_closure_small hB hO (mem_inter_iff.mp hx).1 hε with
    ⟨P, hPB, hxP, hPO, hPsmall⟩
  rcases h.exists_basis_refinement_closure_small hB hW (mem_inter_iff.mp hy).1 hε with
    ⟨Q, hQB, hyQ, hQW, hQsmall⟩
  refine ⟨P, hPB, Q, hQB,
    ⟨x, mem_inter_iff.mpr ⟨hxP, (mem_inter_iff.mp hx).2⟩⟩,
    ⟨y, mem_inter_iff.mpr ⟨hyQ, (mem_inter_iff.mp hy).2⟩⟩,
    subset_trans hPO hOU, subset_trans hQW hWU, ?_, hPsmall, hQsmall⟩
  apply subset_empty_iff_eq_empty.mp
  intro z hz
  have hzOW := mem_inter_iff.mpr
    ⟨hPO z (mem_inter_iff.mp hz).1, hQW z (mem_inter_iff.mp hz).2⟩
  rw [hOW] at hzOW
  exact hzOW

/-- A strict diameter bound, stated without taking a supremum. -/
def HasSmallMetricDiameter (d ε C : V) : Prop :=
  ∀ y ∈ C, ∀ z ∈ C, realLT (d ‘ ⟨y, z⟩ₖ) ε

instance HasSmallMetricDiameter.definable :
    ℒₛₑₜ-relation₃[V] HasSmallMetricDiameter := by
  letI : ℒₛₑₜ-function₂[V] value := value.definable
  change ℒₛₑₜ-relation₃[V] (fun d ε C ↦
    ∀ y ∈ C, ∀ z ∈ C, realLT (d ‘ ⟨y, z⟩ₖ) ε)
  definability

/-- The metric conditions for a pair of children at a prescribed scale. -/
def IsSmallClosureSplit (d X A ε U P Q : V) : Prop :=
  IsNonempty (P ∩ A) ∧ IsNonempty (Q ∩ A) ∧
  closure (metricTopologicalSpace d X) P ⊆ U ∧
  closure (metricTopologicalSpace d X) Q ⊆ U ∧
  closure (metricTopologicalSpace d X) P ∩
    closure (metricTopologicalSpace d X) Q = ∅ ∧
  HasSmallMetricDiameter d ε (closure (metricTopologicalSpace d X) P) ∧
  HasSmallMetricDiameter d ε (closure (metricTopologicalSpace d X) Q)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isSmallClosureSplit_definable (d X A : V) :
    ℒₛₑₜ-relation₄[V] (fun ε U P Q ↦ IsSmallClosureSplit d X A ε U P Q) := by
  change ℒₛₑₜ-relation₄[V] (fun ε U P Q ↦
    IsNonempty (P ∩ A) ∧ IsNonempty (Q ∩ A) ∧
    closure (metricTopologicalSpace d X) P ⊆ U ∧
    closure (metricTopologicalSpace d X) Q ⊆ U ∧
    closure (metricTopologicalSpace d X) P ∩
      closure (metricTopologicalSpace d X) Q = ∅ ∧
    HasSmallMetricDiameter d ε (closure (metricTopologicalSpace d X) P) ∧
    HasSmallMetricDiameter d ε (closure (metricTopologicalSpace d X) Q))
  definability

/-- The splitting selector strengthened for the Cantor tree: it simultaneously
enforces closure containment, disjoint closures, and a prescribed diameter.
Least codes give uniqueness using only ZF. -/
lemma exists_unique_least_small_closure_basis_pair
    {d X A B e U ε : V} (h : IsMetricOn d X)
    (hA : IsPerfect (metricTopologicalSpace d X) A)
    (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hU : U ∈ Topology.topology (metricTopologicalSpace d X))
    (hUA : IsNonempty (U ∩ A)) (hε : realLT realZero ε) :
    ∃! p : V, p ∈ B ×ˢ B ∧
      IsSmallClosureSplit d X A ε U (kpair.π₁ p) (kpair.π₂ p) ∧
      ∀ q ∈ B ×ˢ B,
        IsSmallClosureSplit d X A ε U (kpair.π₁ q) (kpair.π₂ q) →
        countableProductCode e e p ⊆ countableProductCode e e q := by
  have hR : ℒₛₑₜ-relation[V] (fun P Q ↦ IsSmallClosureSplit d X A ε U P Q) := by
    letI := isSmallClosureSplit_definable (V := V) d X A
    definability
  exact exists_unique_least_product_code_of_countable_pred he heInj he heInj hR
    (hA.exists_disjoint_small_closure_basis_subsets h hB hU hUA hε)

/-- The discrete metric on `X`: distance `0` on the diagonal and `1`
off the diagonal. -/
noncomputable def discreteMetric (X : V) : V :=
  {p ∈ (X ×ˢ X) ×ˢ (reals : V) ;
    ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
      ((x = y ∧ p = ⟨⟨x, y⟩ₖ, realZero⟩ₖ) ∨
        (x ≠ y ∧ p = ⟨⟨x, y⟩ₖ, realOne⟩ₖ))}

instance discreteMetric.definable : ℒₛₑₜ-function₁[V] discreteMetric := by
  have hBody : ℒₛₑₜ-relation₃[V] (fun p δ X ↦
      p ∈ δ ↔
        p ∈ prod (prod X X) (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            ((x = y ∧ p = ⟨⟨x, y⟩ₖ, realZero⟩ₖ) ∨
              (x ≠ y ∧ p = ⟨⟨x, y⟩ₖ, realOne⟩ₖ))) := by
    letI : ℒₛₑₜ-function₂[V] prod := prod.definable
    letI : ℒₛₑₜ-function₂[V] kpair := kpair.definable
    definability
  have hRdef : ℒₛₑₜ-relation[V] (fun δ X ↦
      ∀ p : V, p ∈ δ ↔
        p ∈ prod (prod X X) (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            ((x = y ∧ p = ⟨⟨x, y⟩ₖ, realZero⟩ₖ) ∨
              (x ≠ y ∧ p = ⟨⟨x, y⟩ₖ, realOne⟩ₖ))) :=
    Language.Definable.all hBody
  have hEq : (fun δ X : V ↦ δ = discreteMetric X) =
      (fun δ X ↦
        ∀ p : V, p ∈ δ ↔
          p ∈ prod (prod X X) (reals : V) ∧
            ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
              ((x = y ∧ p = ⟨⟨x, y⟩ₖ, realZero⟩ₖ) ∨
                (x ≠ y ∧ p = ⟨⟨x, y⟩ₖ, realOne⟩ₖ))) := by
    funext δ X
    exact propext (by simp [discreteMetric, mem_ext_iff])
  show ℒₛₑₜ-relation[V] (fun δ X : V ↦ δ = discreteMetric X)
  exact hEq ▸ hRdef

lemma discreteMetric_pair_mem_eq {X x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x = y) :
    ⟨⟨x, y⟩ₖ, realZero⟩ₖ ∈ discreteMetric X := by
  have hxyPair : ⟨x, y⟩ₖ ∈ X ×ˢ X := by
    simpa [kpair_mem_iff] using And.intro hx hy
  have hp :
      ⟨⟨x, y⟩ₖ, realZero⟩ₖ ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
        ∃ a : V, a ∈ X ∧ ∃ b : V, b ∈ X ∧
          ((a = b ∧ ⟨⟨x, y⟩ₖ, realZero⟩ₖ = ⟨⟨a, b⟩ₖ, realZero⟩ₖ) ∨
            (a ≠ b ∧ ⟨⟨x, y⟩ₖ, realZero⟩ₖ = ⟨⟨a, b⟩ₖ, realOne⟩ₖ)) := by
    refine ⟨?_, x, hx, y, hy, Or.inl ⟨hxy, rfl⟩⟩
    simpa [kpair_mem_iff] using And.intro hxyPair (realZero_mem_reals (V := V))
  simpa [discreteMetric] using hp

lemma discreteMetric_pair_mem_ne {X x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) :
    ⟨⟨x, y⟩ₖ, realOne⟩ₖ ∈ discreteMetric X := by
  have hxyPair : ⟨x, y⟩ₖ ∈ X ×ˢ X := by
    simpa [kpair_mem_iff] using And.intro hx hy
  have hp :
      ⟨⟨x, y⟩ₖ, realOne⟩ₖ ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
        ∃ a : V, a ∈ X ∧ ∃ b : V, b ∈ X ∧
          ((a = b ∧ ⟨⟨x, y⟩ₖ, realOne⟩ₖ = ⟨⟨a, b⟩ₖ, realZero⟩ₖ) ∨
            (a ≠ b ∧ ⟨⟨x, y⟩ₖ, realOne⟩ₖ = ⟨⟨a, b⟩ₖ, realOne⟩ₖ)) := by
    refine ⟨?_, x, hx, y, hy, Or.inr ⟨hxy, rfl⟩⟩
    simpa [kpair_mem_iff] using And.intro hxyPair (realOne_mem_reals (V := V))
  simpa [discreteMetric] using hp

lemma discreteMetric_mem_function (X : V) :
    discreteMetric X ∈ (reals : V) ^ (X ×ˢ X) := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    have hp' :
        p ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            ((x = y ∧ p = ⟨⟨x, y⟩ₖ, realZero⟩ₖ) ∨
              (x ≠ y ∧ p = ⟨⟨x, y⟩ₖ, realOne⟩ₖ)) := by
      simpa [discreteMetric] using hp
    exact hp'.1
  · intro q hq
    rcases mem_prod_iff.mp hq with ⟨x, hx, y, hy, rfl⟩
    by_cases hxy : x = y
    · refine ExistsUnique.intro realZero
        (discreteMetric_pair_mem_eq (V := V) hx hy hxy) ?_
      intro z hz
      have hz' :
          ∃ a : V, a ∈ X ∧ ∃ b : V, b ∈ X ∧
            ((a = b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realZero⟩ₖ) ∨
              (a ≠ b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realOne⟩ₖ)) := by
        have hmem :
            ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
              ∃ a : V, a ∈ X ∧ ∃ b : V, b ∈ X ∧
                ((a = b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realZero⟩ₖ) ∨
                  (a ≠ b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realOne⟩ₖ)) := by
          simpa [discreteMetric] using hz
        exact hmem.2
      rcases hz' with ⟨a, _ha, b, _hb, hdiag | hoff⟩
      · rcases hdiag with ⟨_hab, hpEq⟩
        exact (kpair_inj hpEq).2
      · rcases hoff with ⟨hab, hpEq⟩
        rcases kpair_inj hpEq with ⟨hpair, _hzEq⟩
        rcases kpair_inj hpair with ⟨hxa, hyb⟩
        have hab' : a = b := by
          rw [← hxa, ← hyb]
          exact hxy
        exact False.elim (hab hab')
    · refine ExistsUnique.intro realOne
        (discreteMetric_pair_mem_ne (V := V) hx hy hxy) ?_
      intro z hz
      have hz' :
          ∃ a : V, a ∈ X ∧ ∃ b : V, b ∈ X ∧
            ((a = b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realZero⟩ₖ) ∨
              (a ≠ b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realOne⟩ₖ)) := by
        have hmem :
            ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
              ∃ a : V, a ∈ X ∧ ∃ b : V, b ∈ X ∧
                ((a = b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realZero⟩ₖ) ∨
                  (a ≠ b ∧ ⟨⟨x, y⟩ₖ, z⟩ₖ = ⟨⟨a, b⟩ₖ, realOne⟩ₖ)) := by
          simpa [discreteMetric] using hz
        exact hmem.2
      rcases hz' with ⟨a, _ha, b, _hb, hdiag | hoff⟩
      · rcases hdiag with ⟨hab, hpEq⟩
        rcases kpair_inj hpEq with ⟨hpair, _hzEq⟩
        rcases kpair_inj hpair with ⟨hxa, hyb⟩
        have hxy' : x = y := by
          rw [hxa, hyb]
          exact hab
        exact False.elim (hxy hxy')
      · rcases hoff with ⟨_hab, hpEq⟩
        exact (kpair_inj hpEq).2

lemma discreteMetric_value_eq {X x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x = y) :
    (discreteMetric X) ‘ ⟨x, y⟩ₖ = realZero :=
  value_eq_of_kpair_mem (discreteMetric_mem_function (V := V) X)
    (discreteMetric_pair_mem_eq (V := V) hx hy hxy)

lemma discreteMetric_value_self {X x : V} (hx : x ∈ X) :
    (discreteMetric X) ‘ ⟨x, x⟩ₖ = realZero :=
  discreteMetric_value_eq (V := V) hx hx rfl

lemma discreteMetric_value_ne {X x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) :
    (discreteMetric X) ‘ ⟨x, y⟩ₖ = realOne :=
  value_eq_of_kpair_mem (discreteMetric_mem_function (V := V) X)
    (discreteMetric_pair_mem_ne (V := V) hx hy hxy)

lemma discreteMetric_value_nonneg {X x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    realLE realZero ((discreteMetric X) ‘ ⟨x, y⟩ₖ) := by
  by_cases hxy : x = y
  · rw [discreteMetric_value_eq (V := V) hx hy hxy]
    exact realLE_refl (V := V) realZero_mem_reals
  · rw [discreteMetric_value_ne (V := V) hx hy hxy]
    exact realZero_le_realOne (V := V)

lemma discreteMetric_isMetricOn (X : V) :
    IsMetricOn (discreteMetric X) X := by
  refine ⟨discreteMetric_mem_function (V := V) X, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact discreteMetric_value_self (V := V) hx
  · intro x hx y hy
    by_cases hxy : x = y
    · rw [discreteMetric_value_eq (V := V) hx hy hxy]
      rw [discreteMetric_value_eq (V := V) hy hx hxy.symm]
    · have hyx : y ≠ x := fun hyx => hxy hyx.symm
      rw [discreteMetric_value_ne (V := V) hx hy hxy]
      rw [discreteMetric_value_ne (V := V) hy hx hyx]
  · intro x hx y hy hzero
    by_cases hxy : x = y
    · exact hxy
    · have hone : (discreteMetric X) ‘ ⟨x, y⟩ₖ = realOne :=
        discreteMetric_value_ne (V := V) hx hy hxy
      have hOneZero : (realOne : V) = realZero := by
        simpa [hone] using hzero
      exact False.elim (realOne_ne_realZero (V := V) hOneZero)
  · intro x hx y hy
    exact discreteMetric_value_nonneg (V := V) hx hy
  · intro x hx y hy z hz
    by_cases hxz : x = z
    · have hleft : (discreteMetric X) ‘ ⟨x, z⟩ₖ = realZero :=
        discreteMetric_value_eq (V := V) hx hz hxz
      have hxy0 : realLE realZero ((discreteMetric X) ‘ ⟨x, y⟩ₖ) :=
        discreteMetric_value_nonneg (V := V) hx hy
      have hyz0 : realLE realZero ((discreteMetric X) ‘ ⟨y, z⟩ₖ) :=
        discreteMetric_value_nonneg (V := V) hy hz
      have hsum0 :
          realLE realZero
            (realAdd ((discreteMetric X) ‘ ⟨x, y⟩ₖ)
              ((discreteMetric X) ‘ ⟨y, z⟩ₖ)) :=
        realZero_le_realAdd (V := V) hxy0 hyz0
      simpa [hleft] using hsum0
    · by_cases hxy : x = y
      · have hyz : y ≠ z := by
          intro hyz
          exact hxz (by rw [hxy, hyz])
        rw [discreteMetric_value_ne (V := V) hx hz hxz]
        rw [discreteMetric_value_eq (V := V) hx hy hxy]
        rw [discreteMetric_value_ne (V := V) hy hz hyz]
        simpa [realAdd_zero_left (V := V) (realOne_mem_reals (V := V))]
          using realLE_refl (V := V) (realOne_mem_reals (V := V))
      · have hleft : (discreteMetric X) ‘ ⟨x, z⟩ₖ = realOne :=
          discreteMetric_value_ne (V := V) hx hz hxz
        have hxyVal : (discreteMetric X) ‘ ⟨x, y⟩ₖ = realOne :=
          discreteMetric_value_ne (V := V) hx hy hxy
        have hyz0 : realLE realZero ((discreteMetric X) ‘ ⟨y, z⟩ₖ) :=
          discreteMetric_value_nonneg (V := V) hy hz
        have hle :
            realLE (realOne : V)
              (realAdd (realOne : V) ((discreteMetric X) ‘ ⟨y, z⟩ₖ)) :=
          realLE_self_add_of_nonneg_right (V := V)
            (realOne_mem_reals (V := V)) hyz0
        simpa [hleft, hxyVal] using hle

lemma discreteMetric_metricTopology_eq (X : V) :
    metricTopology (discreteMetric X) X = discreteTopology X := by
  ext U
  constructor
  · intro hU
    have htop : IsTopologyOn (metricTopology (discreteMetric X) X) X :=
      metricTopology_isTopology (V := V) (discreteMetric_isMetricOn (V := V) X)
    exact (mem_discreteTopology_iff (X := X) (U := U)).2
      (htop.member_subset_space hU)
  · intro hU
    have hUX : U ⊆ X := (mem_discreteTopology_iff (X := X) (U := U)).mp hU
    rw [metricTopology]
    refine (mem_basisTopology_iff (B := metricBasis (discreteMetric X) X)
      (X := X) (U := U)).2 ⟨hUX, ?_⟩
    intro x hxU
    have hx : x ∈ X := hUX x hxU
    refine ⟨metricBall (discreteMetric X) X x realOne,
      metricBall_mem_basis (d := discreteMetric X) hx (realZero_lt_realOne (V := V)), ?_, ?_⟩
    · exact (mem_metricBall_iff (d := discreteMetric X) (X := X)
        (x := x) (ε := realOne) (y := x)).2
        ⟨hx, by simpa [discreteMetric_value_self (V := V) hx] using
          realZero_lt_realOne (V := V)⟩
    · intro y hyBall
      rcases (mem_metricBall_iff (d := discreteMetric X) (X := X)
        (x := x) (ε := realOne) (y := y)).mp hyBall with ⟨hy, hxyLt⟩
      by_cases hxy : x = y
      · simpa [← hxy] using hxU
      · have hone : (discreteMetric X) ‘ ⟨x, y⟩ₖ = realOne :=
          discreteMetric_value_ne (V := V) hx hy hxy
        have hlt : realLT (realOne : V) (realOne : V) := by
          simpa [hone] using hxyLt
        exact False.elim (realLT_irrefl (V := V) hlt)

lemma discreteMetric_metricTopologicalSpace_eq (X : V) :
    metricTopologicalSpace (discreteMetric X) X = discreteSpace X := by
  simp [metricTopologicalSpace, discreteSpace, discreteMetric_metricTopology_eq (V := V) X]

/-- The bounded metric associated to `d`, given by `min (d x y) 1`. -/
noncomputable def boundedMetric (d X : V) : V :=
  {p ∈ (X ×ˢ X) ×ˢ (reals : V) ;
    ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
      p = ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ}

instance boundedMetric.definable : ℒₛₑₜ-function₂[V] boundedMetric := by
  have hBody : ℒₛₑₜ-relation₄[V] (fun p B d X ↦
      p ∈ B ↔
        p ∈ prod (prod X X) (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            p = ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ) := by
    letI : ℒₛₑₜ-function₂[V] prod := prod.definable
    letI : ℒₛₑₜ-function₂[V] kpair := kpair.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₂[V] realMin := realMin.definable
    definability
  have hRdef : ℒₛₑₜ-relation₃[V] (fun B d X ↦
      ∀ p : V, p ∈ B ↔
        p ∈ prod (prod X X) (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            p = ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ) :=
    Language.Definable.all hBody
  have hEq : (fun B d X : V ↦ B = boundedMetric d X) =
      (fun B d X ↦
        ∀ p : V, p ∈ B ↔
          p ∈ prod (prod X X) (reals : V) ∧
            ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
              p = ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ) := by
    funext B d X
    exact propext (by simp [boundedMetric, mem_ext_iff])
  show ℒₛₑₜ-relation₃[V] (fun B d X ↦ B = boundedMetric d X)
  exact hEq ▸ hRdef

lemma boundedMetric_pair_mem {d X x y : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hy : y ∈ X) :
    ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ ∈
      boundedMetric d X := by
  have hxy : ⟨x, y⟩ₖ ∈ X ×ˢ X := by
    simpa [kpair_mem_iff] using And.intro hx hy
  have hdist : realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V) ∈ (reals : V) :=
    realMin_mem_reals (V := V) (h.value_mem_reals hx hy)
      (realOne_mem_reals (V := V))
  have hp :
      ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ ∈
          (X ×ˢ X) ×ˢ (reals : V) ∧
        ∃ x' : V, x' ∈ X ∧ ∃ y' : V, y' ∈ X ∧
          ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ =
            ⟨⟨x', y'⟩ₖ, realMin (d ‘ ⟨x', y'⟩ₖ) (realOne : V)⟩ₖ := by
    refine ⟨?_, x, hx, y, hy, rfl⟩
    simpa [kpair_mem_iff] using And.intro hxy hdist
  simpa [boundedMetric] using hp

lemma boundedMetric_mem_function {d X : V} (h : IsMetricOn d X) :
    boundedMetric d X ∈ (reals : V) ^ (X ×ˢ X) := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    have hp' :
        p ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            p = ⟨⟨x, y⟩ₖ, realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)⟩ₖ := by
      simpa [boundedMetric] using hp
    exact hp'.1
  · intro p hp
    rcases mem_prod_iff.mp hp with ⟨x, hx, y, hy, rfl⟩
    refine ExistsUnique.intro (realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V))
      (boundedMetric_pair_mem (V := V) h hx hy) ?_
    intro z hz
    have hz' :
        ∃ x' : V, x' ∈ X ∧ ∃ y' : V, y' ∈ X ∧
          ⟨⟨x, y⟩ₖ, z⟩ₖ =
            ⟨⟨x', y'⟩ₖ, realMin (d ‘ ⟨x', y'⟩ₖ) (realOne : V)⟩ₖ := by
      have hmem :
          ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
            ∃ x' : V, x' ∈ X ∧ ∃ y' : V, y' ∈ X ∧
              ⟨⟨x, y⟩ₖ, z⟩ₖ =
                ⟨⟨x', y'⟩ₖ, realMin (d ‘ ⟨x', y'⟩ₖ) (realOne : V)⟩ₖ := by
        simpa [boundedMetric] using hz
      exact hmem.2
    rcases hz' with ⟨x', _hx', y', _hy', hpEq⟩
    rcases kpair_inj hpEq with ⟨hxyEq, hzEq⟩
    rcases kpair_inj hxyEq with ⟨hxEq, hyEq⟩
    simpa [hxEq.symm, hyEq.symm] using hzEq

lemma boundedMetric_value {d X x y : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hy : y ∈ X) :
    (boundedMetric d X) ‘ ⟨x, y⟩ₖ =
      realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V) :=
  value_eq_of_kpair_mem (boundedMetric_mem_function (V := V) h)
    (boundedMetric_pair_mem (V := V) h hx hy)

lemma boundedMetric_value_le_original {d X x y : V} (h : IsMetricOn d X)
    (hx : x ∈ X) (hy : y ∈ X) :
    realLE ((boundedMetric d X) ‘ ⟨x, y⟩ₖ) (d ‘ ⟨x, y⟩ₖ) := by
  rw [boundedMetric_value (V := V) h hx hy]
  exact realMin_le_left (V := V) (h.value_mem_reals hx hy)
    (realOne_mem_reals (V := V))

lemma boundedMetric_isMetricOn {d X : V} (h : IsMetricOn d X) :
    IsMetricOn (boundedMetric d X) X := by
  refine ⟨boundedMetric_mem_function (V := V) h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [boundedMetric_value (V := V) h hx hx, h.zero x hx]
    exact realMin_eq_left (V := V) (realZero_le_realOne (V := V))
  · intro x hx y hy
    rw [boundedMetric_value (V := V) h hx hy,
      boundedMetric_value (V := V) h hy hx, h.symmetry x hx y hy]
  · intro x hx y hy hzero
    have hdxy : d ‘ ⟨x, y⟩ₖ ∈ (reals : V) := h.value_mem_reals hx hy
    by_cases hd1 : realLE (d ‘ ⟨x, y⟩ₖ) (realOne : V)
    · apply h.eq_of_zero x hx y hy
      simpa [boundedMetric_value (V := V) h hx hy, realMin_eq_left (V := V) hd1]
        using hzero
    · have hOneZero : (realOne : V) = realZero := by
        simpa [boundedMetric_value (V := V) h hx hy,
          realMin_eq_right (V := V) hd1] using hzero
      exact False.elim (realOne_ne_realZero (V := V) hOneZero)
  · intro x hx y hy
    rw [boundedMetric_value (V := V) h hx hy]
    exact realMin_nonneg (V := V) (h.nonneg x hx y hy)
      (realZero_le_realOne (V := V))
  · intro x hx y hy z hz
    rw [boundedMetric_value (V := V) h hx hz,
      boundedMetric_value (V := V) h hx hy,
      boundedMetric_value (V := V) h hy hz]
    exact realMin_one_triangle (V := V)
      (h.nonneg x hx y hy) (h.nonneg y hy z hz)
      (h.triangle x hx y hy z hz)

lemma boundedMetric_metricTopology_eq {d X : V} (h : IsMetricOn d X) :
    metricTopology (boundedMetric d X) X = metricTopology d X := by
  let ρ : V := boundedMetric d X
  have hρ : IsMetricOn ρ X := by
    dsimp [ρ]
    exact boundedMetric_isMetricOn (V := V) h
  change basisTopology (metricBasis ρ X) X = basisTopology (metricBasis d X) X
  apply IsBasisOn.basisTopology_eq_of_refined_basis
  · intro U hU
    rcases (mem_metricBasis_iff (d := ρ) (X := X) (U := U)).mp hU with
      ⟨hUsub, a, ha, ε, hε, rfl⟩
    refine (mem_basisTopology_iff (B := metricBasis d X) (X := X)
      (U := metricBall ρ X a ε)).2 ⟨hUsub, ?_⟩
    intro x hxBall
    rcases (mem_metricBall_iff (d := ρ) (X := X) (x := a) (ε := ε) (y := x)).mp
      hxBall with ⟨hx, hax⟩
    let margin : V := realAdd ε (realNeg (ρ ‘ ⟨a, x⟩ₖ))
    have hρax : ρ ‘ ⟨a, x⟩ₖ ∈ (reals : V) := hρ.value_mem_reals ha hx
    have hmarginPos : realLT realZero margin := by
      dsimp [margin]
      exact (realLT_iff_realZero_LT_add_neg (V := V) hρax hε.2.1).1 hax
    refine ⟨metricBall d X x margin, metricBall_mem_basis (d := d) hx hmarginPos, ?_, ?_⟩
    · exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := margin) (y := x)).2
        ⟨hx, by simpa [h.zero x hx] using hmarginPos⟩
    · intro y hyBall
      rcases (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := margin) (y := y)).mp
        hyBall with ⟨hy, hdxy⟩
      have hρxy_le_dxy : realLE (ρ ‘ ⟨x, y⟩ₖ) (d ‘ ⟨x, y⟩ₖ) := by
        dsimp [ρ]
        exact boundedMetric_value_le_original (V := V) h hx hy
      have hρxy_lt_margin : realLT (ρ ‘ ⟨x, y⟩ₖ) margin :=
        realLT_of_realLE_of_realLT (V := V) hρxy_le_dxy hdxy
      have hyρBall : y ∈ metricBall ρ X x margin :=
        (mem_metricBall_iff (d := ρ) (X := X) (x := x) (ε := margin) (y := y)).2
          ⟨hy, hρxy_lt_margin⟩
      have hmarginLe :
          realLE margin (realAdd ε (realNeg (ρ ‘ ⟨a, x⟩ₖ))) := by
        dsimp [margin]
        exact realLE_refl (V := V) hmarginPos.2.1
      exact hρ.metricBall_subset_of_radius_le_sub ha hx hax hmarginLe y hyρBall
  · intro U hU x hxU
    rcases (mem_metricBasis_iff (d := d) (X := X) (U := U)).mp hU with
      ⟨_hUsub, a, ha, ε, hε, rfl⟩
    rcases (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := x)).mp
      hxU with ⟨hx, hax⟩
    let margin : V := realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))
    have hdax : d ‘ ⟨a, x⟩ₖ ∈ (reals : V) := h.value_mem_reals ha hx
    have hmarginPos : realLT realZero margin := by
      dsimp [margin]
      exact (realLT_iff_realZero_LT_add_neg (V := V) hdax hε.2.1).1 hax
    let η : V := realMin margin (realOne : V)
    have hηPos : realLT realZero η := by
      dsimp [η]
      exact realMin_pos (V := V) hmarginPos (realZero_lt_realOne (V := V))
    refine ⟨metricBall ρ X x η, metricBall_mem_basis (d := ρ) hx hηPos, ?_, ?_⟩
    · exact (mem_metricBall_iff (d := ρ) (X := X) (x := x) (ε := η) (y := x)).2
        ⟨hx, by simpa [hρ.zero x hx] using hηPos⟩
    · intro y hyρBall
      rcases (mem_metricBall_iff (d := ρ) (X := X) (x := x) (ε := η) (y := y)).mp
        hyρBall with ⟨hy, hρxy⟩
      have hdxy : d ‘ ⟨x, y⟩ₖ ∈ (reals : V) := h.value_mem_reals hx hy
      have hηleOne : realLE η (realOne : V) := by
        dsimp [η]
        exact realMin_le_right (V := V) hmarginPos.2.1 (realOne_mem_reals (V := V))
      have hminxy : realLT (realMin (d ‘ ⟨x, y⟩ₖ) (realOne : V)) η := by
        dsimp [ρ] at hρxy
        simpa [boundedMetric_value (V := V) h hx hy] using hρxy
      have hdxy_lt_η : realLT (d ‘ ⟨x, y⟩ₖ) η :=
        realLT_of_realMin_lt_of_le_right (V := V) hdxy (realOne_mem_reals (V := V))
          hminxy hηleOne
      have hyDη : y ∈ metricBall d X x η :=
        (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := η) (y := y)).2
          ⟨hy, hdxy_lt_η⟩
      have hηleMargin :
          realLE η (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))) := by
        dsimp [η, margin]
        exact realMin_le_left (V := V) hmarginPos.2.1 (realOne_mem_reals (V := V))
      exact h.metricBall_subset_of_radius_le_sub ha hx hax hηleMargin y hyDη

lemma boundedMetric_metricTopologicalSpace_eq {d X : V} (h : IsMetricOn d X) :
    metricTopologicalSpace (boundedMetric d X) X = metricTopologicalSpace d X := by
  simp [metricTopologicalSpace, boundedMetric_metricTopology_eq (V := V) h]

/-- Scaling a metric `d` by the real factor `c`. -/
noncomputable def scaledMetric (c d X : V) : V :=
  {p ∈ (X ×ˢ X) ×ˢ (reals : V) ;
    ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
      p = ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ}

instance scaledMetric.definable : ℒₛₑₜ-function₃[V] scaledMetric := by
  have hBody : ℒₛₑₜ-relation₅[V] (fun p σ c d X ↦
      p ∈ σ ↔
        p ∈ prod (prod X X) (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            p = ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ) := by
    letI : ℒₛₑₜ-function₂[V] prod := prod.definable
    letI : ℒₛₑₜ-function₂[V] kpair := kpair.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₂[V] realMul := realMul.definable
    definability
  have hRdef : ℒₛₑₜ-relation₄[V] (fun σ c d X ↦
      ∀ p : V, p ∈ σ ↔
        p ∈ prod (prod X X) (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            p = ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ) :=
    Language.Definable.all hBody
  have hEq : (fun σ c d X : V ↦ σ = scaledMetric c d X) =
      (fun σ c d X ↦
        ∀ p : V, p ∈ σ ↔
          p ∈ prod (prod X X) (reals : V) ∧
            ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
              p = ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ) := by
    funext σ c d X
    exact propext (by simp [scaledMetric, mem_ext_iff])
  show ℒₛₑₜ-relation₄[V] (fun σ c d X ↦ σ = scaledMetric c d X)
  exact hEq ▸ hRdef

lemma scaledMetric_pair_mem {c d X x y : V} (h : IsMetricOn d X)
    (hc : c ∈ (reals : V)) (hx : x ∈ X) (hy : y ∈ X) :
    ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ ∈ scaledMetric c d X := by
  have hxy : ⟨x, y⟩ₖ ∈ X ×ˢ X := by
    simpa [kpair_mem_iff] using And.intro hx hy
  have hdist : realMul c (d ‘ ⟨x, y⟩ₖ) ∈ (reals : V) :=
    realMul_mem_reals (V := V) hc (h.value_mem_reals hx hy)
  have hp :
      ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ ∈
          (X ×ˢ X) ×ˢ (reals : V) ∧
        ∃ x' : V, x' ∈ X ∧ ∃ y' : V, y' ∈ X ∧
          ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ =
            ⟨⟨x', y'⟩ₖ, realMul c (d ‘ ⟨x', y'⟩ₖ)⟩ₖ := by
    refine ⟨?_, x, hx, y, hy, rfl⟩
    simpa [kpair_mem_iff] using And.intro hxy hdist
  simpa [scaledMetric] using hp

lemma scaledMetric_mem_function {c d X : V} (h : IsMetricOn d X)
    (hc : c ∈ (reals : V)) :
    scaledMetric c d X ∈ (reals : V) ^ (X ×ˢ X) := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    have hp' :
        p ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
          ∃ x : V, x ∈ X ∧ ∃ y : V, y ∈ X ∧
            p = ⟨⟨x, y⟩ₖ, realMul c (d ‘ ⟨x, y⟩ₖ)⟩ₖ := by
      simpa [scaledMetric] using hp
    exact hp'.1
  · intro p hp
    rcases mem_prod_iff.mp hp with ⟨x, hx, y, hy, rfl⟩
    refine ExistsUnique.intro (realMul c (d ‘ ⟨x, y⟩ₖ))
      (scaledMetric_pair_mem (V := V) h hc hx hy) ?_
    intro z hz
    have hz' :
        ∃ x' : V, x' ∈ X ∧ ∃ y' : V, y' ∈ X ∧
          ⟨⟨x, y⟩ₖ, z⟩ₖ =
            ⟨⟨x', y'⟩ₖ, realMul c (d ‘ ⟨x', y'⟩ₖ)⟩ₖ := by
      have hmem :
          ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ (X ×ˢ X) ×ˢ (reals : V) ∧
            ∃ x' : V, x' ∈ X ∧ ∃ y' : V, y' ∈ X ∧
              ⟨⟨x, y⟩ₖ, z⟩ₖ =
                ⟨⟨x', y'⟩ₖ, realMul c (d ‘ ⟨x', y'⟩ₖ)⟩ₖ := by
        simpa [scaledMetric] using hz
      exact hmem.2
    rcases hz' with ⟨x', _hx', y', _hy', hpEq⟩
    rcases kpair_inj hpEq with ⟨hxyEq, hzEq⟩
    rcases kpair_inj hxyEq with ⟨hxEq, hyEq⟩
    simpa [hxEq.symm, hyEq.symm] using hzEq

lemma scaledMetric_value {c d X x y : V} (h : IsMetricOn d X)
    (hc : c ∈ (reals : V)) (hx : x ∈ X) (hy : y ∈ X) :
    (scaledMetric c d X) ‘ ⟨x, y⟩ₖ = realMul c (d ‘ ⟨x, y⟩ₖ) :=
  value_eq_of_kpair_mem (scaledMetric_mem_function (V := V) h hc)
    (scaledMetric_pair_mem (V := V) h hc hx hy)

lemma scaledMetric_isMetricOn {c d X : V} (h : IsMetricOn d X)
    (hcPos : realLT realZero c) :
    IsMetricOn (scaledMetric c d X) X := by
  have hc : c ∈ (reals : V) := hcPos.2.1
  refine ⟨scaledMetric_mem_function (V := V) h hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [scaledMetric_value (V := V) h hc hx hx, h.zero x hx]
    exact realMul_zero_right (V := V)
  · intro x hx y hy
    rw [scaledMetric_value (V := V) h hc hx hy,
      scaledMetric_value (V := V) h hc hy hx, h.symmetry x hx y hy]
  · intro x hx y hy hzero
    apply h.eq_of_zero x hx y hy
    have hdxy : d ‘ ⟨x, y⟩ₖ ∈ (reals : V) := h.value_mem_reals hx hy
    have hcNe : c ≠ realZero := real_ne_zero_of_pos (V := V) hcPos
    have hinv : realInv c ∈ (reals : V) := realInv_mem_reals (V := V) hc hcNe
    have hcd0 : realMul c (d ‘ ⟨x, y⟩ₖ) = realZero := by
      simpa [scaledMetric_value (V := V) h hc hx hy] using hzero
    calc
      d ‘ ⟨x, y⟩ₖ = realMul realOne (d ‘ ⟨x, y⟩ₖ) := by
            symm
            exact realMul_one_left (V := V) hdxy
      _ = realMul (realMul (realInv c) c) (d ‘ ⟨x, y⟩ₖ) := by
            rw [realMul_inv_left (V := V) hc hcNe]
      _ = realMul (realInv c) (realMul c (d ‘ ⟨x, y⟩ₖ)) := by
            rw [realMul_assoc (V := V) hinv hc hdxy]
      _ = realMul (realInv c) realZero := by
            rw [hcd0]
      _ = realZero := by
            rw [realMul_zero_right (V := V)]
  · intro x hx y hy
    have hd0 : realLE realZero (d ‘ ⟨x, y⟩ₖ) := h.nonneg x hx y hy
    have hle := realLE_mul_left_of_pos (V := V) hcPos hd0
    simpa [scaledMetric_value (V := V) h hc hx hy, realMul_zero_right (V := V)] using hle
  · intro x hx y hy z hz
    have hdxy : d ‘ ⟨x, y⟩ₖ ∈ (reals : V) := h.value_mem_reals hx hy
    have hdyz : d ‘ ⟨y, z⟩ₖ ∈ (reals : V) := h.value_mem_reals hy hz
    have hle := realLE_mul_left_of_pos (V := V) hcPos (h.triangle x hx y hy z hz)
    have hdist :
        realMul c (realAdd (d ‘ ⟨x, y⟩ₖ) (d ‘ ⟨y, z⟩ₖ)) =
          realAdd (realMul c (d ‘ ⟨x, y⟩ₖ)) (realMul c (d ‘ ⟨y, z⟩ₖ)) := by
      rw [realMul_distrib_right (V := V) hc hdxy hdyz]
    rw [scaledMetric_value (V := V) h hc hx hz,
      scaledMetric_value (V := V) h hc hx hy,
      scaledMetric_value (V := V) h hc hy hz]
    simpa [hdist] using hle

lemma scaledMetric_ball_eq_original_inv {c d X x ε : V}
    (h : IsMetricOn d X) (hcPos : realLT realZero c)
    (hx : x ∈ X) (hε : realLT realZero ε) :
    metricBall (scaledMetric c d X) X x ε =
      metricBall d X x (realMul ε (realInv c)) := by
  have hc : c ∈ (reals : V) := hcPos.2.1
  have hcNe : c ≠ realZero := real_ne_zero_of_pos (V := V) hcPos
  have hinvPos : realLT realZero (realInv c) := realInv_pos (V := V) hcPos
  have hinv : realInv c ∈ (reals : V) := hinvPos.2.1
  ext y
  constructor
  · intro hyScaled
    rcases (mem_metricBall_iff (d := scaledMetric c d X) (X := X) (x := x)
      (ε := ε) (y := y)).mp hyScaled with ⟨hy, hscaled⟩
    have hdist : d ‘ ⟨x, y⟩ₖ ∈ (reals : V) := h.value_mem_reals hx hy
    have hscaled' : realLT (realMul c (d ‘ ⟨x, y⟩ₖ)) ε := by
      simpa [scaledMetric_value (V := V) h hc hx hy] using hscaled
    have hmul := realLT_mul_right_of_pos (V := V) hscaled' hinvPos
    have hleft :
        realMul (realMul c (d ‘ ⟨x, y⟩ₖ)) (realInv c) = d ‘ ⟨x, y⟩ₖ := by
      calc
        realMul (realMul c (d ‘ ⟨x, y⟩ₖ)) (realInv c)
            = realMul (realMul (d ‘ ⟨x, y⟩ₖ) c) (realInv c) := by
                rw [realMul_comm (V := V) hc hdist]
        _ = realMul (d ‘ ⟨x, y⟩ₖ) (realMul c (realInv c)) := by
                rw [realMul_assoc (V := V) hdist hc hinv]
        _ = realMul (d ‘ ⟨x, y⟩ₖ) realOne := by
                rw [realMul_inv_right (V := V) hc hcNe]
        _ = d ‘ ⟨x, y⟩ₖ := by
                rw [realMul_one_right (V := V) hdist]
    exact (mem_metricBall_iff (d := d) (X := X) (x := x)
      (ε := realMul ε (realInv c)) (y := y)).2
      ⟨hy, by simpa [hleft] using hmul⟩
  · intro hyOriginal
    rcases (mem_metricBall_iff (d := d) (X := X) (x := x)
      (ε := realMul ε (realInv c)) (y := y)).mp hyOriginal with ⟨hy, hdxy⟩
    have hεReal : ε ∈ (reals : V) := hε.2.1
    have hright :
        realMul c (realMul ε (realInv c)) = ε := by
      calc
        realMul c (realMul ε (realInv c))
            = realMul (realMul ε (realInv c)) c := by
                rw [realMul_comm (V := V) hc
                  (realMul_mem_reals (V := V) hεReal hinv)]
        _ = realMul ε (realMul (realInv c) c) := by
                rw [realMul_assoc (V := V) hεReal hinv hc]
        _ = realMul ε realOne := by
                rw [realMul_inv_left (V := V) hc hcNe]
        _ = ε := by
                rw [realMul_one_right (V := V) hεReal]
    have hscaled : realLT (realMul c (d ‘ ⟨x, y⟩ₖ)) ε := by
      have h := realLT_mul_left_of_pos (V := V) hcPos hdxy
      simpa [hright] using h
    exact (mem_metricBall_iff (d := scaledMetric c d X) (X := X) (x := x)
      (ε := ε) (y := y)).2
      ⟨hy, by simpa [scaledMetric_value (V := V) h hc hx hy] using hscaled⟩

lemma scaledMetric_ball_scaled_radius_eq_original {c d X x ε : V}
    (h : IsMetricOn d X) (hcPos : realLT realZero c)
    (hx : x ∈ X) (hε : realLT realZero ε) :
    metricBall (scaledMetric c d X) X x (realMul c ε) =
      metricBall d X x ε := by
  have hc : c ∈ (reals : V) := hcPos.2.1
  have hcNe : c ≠ realZero := real_ne_zero_of_pos (V := V) hcPos
  have hinv : realInv c ∈ (reals : V) :=
    realInv_mem_reals (V := V) hc hcNe
  have hεReal : ε ∈ (reals : V) := hε.2.1
  have hscalePos : realLT realZero (realMul c ε) :=
    realMul_pos (V := V) hcPos hε
  have hEq :
      realMul (realMul c ε) (realInv c) = ε := by
    calc
      realMul (realMul c ε) (realInv c)
          = realMul (realMul ε c) (realInv c) := by
              rw [realMul_comm (V := V) hc hεReal]
      _ = realMul ε (realMul c (realInv c)) := by
              rw [realMul_assoc (V := V) hεReal hc hinv]
      _ = realMul ε realOne := by
              rw [realMul_inv_right (V := V) hc hcNe]
      _ = ε := by
              rw [realMul_one_right (V := V) hεReal]
  simpa [hEq] using
    scaledMetric_ball_eq_original_inv (V := V) h hcPos hx hscalePos

lemma scaledMetric_metricTopology_eq {c d X : V} (h : IsMetricOn d X)
    (hcPos : realLT realZero c) :
    metricTopology (scaledMetric c d X) X = metricTopology d X := by
  let σ : V := scaledMetric c d X
  have hσ : IsMetricOn σ X := by
    dsimp [σ]
    exact scaledMetric_isMetricOn (V := V) h hcPos
  change basisTopology (metricBasis σ X) X = basisTopology (metricBasis d X) X
  apply IsBasisOn.basisTopology_eq_of_refined_basis
  · intro U hU
    rcases (mem_metricBasis_iff (d := σ) (X := X) (U := U)).mp hU with
      ⟨_hUsub, a, ha, ε, hε, rfl⟩
    have hEq :
        metricBall σ X a ε = metricBall d X a (realMul ε (realInv c)) := by
      dsimp [σ]
      exact scaledMetric_ball_eq_original_inv (V := V) h hcPos ha hε
    have hδPos : realLT realZero (realMul ε (realInv c)) :=
      realMul_pos (V := V) hε (realInv_pos (V := V) hcPos)
    rw [hEq]
    exact h.metricBasis_isBasis.mem_basisTopology
      (metricBall_mem_basis (d := d) ha hδPos)
  · intro U hU x hxU
    rcases (mem_metricBasis_iff (d := d) (X := X) (U := U)).mp hU with
      ⟨_hUsub, a, ha, ε, hε, rfl⟩
    let δ : V := realMul c ε
    have hδPos : realLT realZero δ := by
      dsimp [δ]
      exact realMul_pos (V := V) hcPos hε
    refine ⟨metricBall σ X a δ, metricBall_mem_basis (d := σ) ha hδPos, ?_, ?_⟩
    · have hEq : metricBall σ X a δ = metricBall d X a ε := by
        dsimp [σ, δ]
        exact scaledMetric_ball_scaled_radius_eq_original (V := V) h hcPos ha hε
      simpa [hEq] using hxU
    · intro y hy
      have hEq : metricBall σ X a δ = metricBall d X a ε := by
        dsimp [σ, δ]
        exact scaledMetric_ball_scaled_radius_eq_original (V := V) h hcPos ha hε
      simpa [hEq] using hy

lemma scaledMetric_metricTopologicalSpace_eq {c d X : V} (h : IsMetricOn d X)
    (hcPos : realLT realZero c) :
    metricTopologicalSpace (scaledMetric c d X) X = metricTopologicalSpace d X := by
  simp [metricTopologicalSpace, scaledMetric_metricTopology_eq (V := V) h hcPos]

attribute [local aesop 5 (rule_sets := [Definability]) safe]
  LO.FirstOrder.Language.DefinableFunction₄.comp
  LO.FirstOrder.Language.DefinableFunction₅.comp

lemma metricTopologicalSpace_secondCountable_of_separable {d X : V}
    (h : IsMetricOn d X)
    (hsep : IsSeparable (metricTopologicalSpace d X)) :
    IsSecondCountable (metricTopologicalSpace d X) := by
  rcases hsep.exists_countable_dense with ⟨D, hDcount, hDdense⟩
  rcases hDcount with ⟨e, heFun, heInj⟩
  have hDsubX : D ⊆ X := by
    simpa using hDdense.subset_space
  have heRangeSubω : range e ⊆ (ω : V) := range_subset_of_mem_function heFun
  have hInvFun : inverse e ∈ D ^ range e :=
    inverse_mem_function_of_mem_function_of_injective heFun heInj
  let A : V := range e ×ˢ ((ω : V) \ ({0} : V))
  have hAsub : A ⊆ (ω : V) ×ˢ (ω : V) := by
    intro p hp
    rcases mem_prod_iff.mp hp with ⟨m, hm, n, hn, rfl⟩
    have hnω : n ∈ (ω : V) := (mem_sdiff_iff.mp hn).1
    exact mem_prod_iff.mpr ⟨m, heRangeSubω m hm, n, hnω, rfl⟩
  let einv : V := inverse e
  let G : V → V → Prop := fun p U ↦
    p ∈ A ∧
      ∃ c : V, ⟨kpair.π₁ p, c⟩ₖ ∈ einv ∧
        ∃ q : V, q ∈ (rationals : V) ∧ rationalPos q ∧
          rationalMul (rationalOfNat (kpair.π₂ p)) q = rationalOfNat (1 : V) ∧
          U = metricBall d X c (realOfRational q)
  have hGfun : ∀ p : V, p ∈ A → ∃! U : V, G p U := by
    intro p hpA
    rcases mem_prod_iff.mp hpA with ⟨m, hmRange, n, hnDiff, rfl⟩
    have hnω : n ∈ (ω : V) := (mem_sdiff_iff.mp hnDiff).1
    have hn0 : n ≠ (0 : V) := by
      intro hn0
      exact (mem_sdiff_iff.mp hnDiff).2 (by simp [hn0])
    have hnPos : rationalPos (rationalOfNat n) :=
      rationalOfNat_pos_of_mem_ω_ne_zero (V := V) hnω hn0
    rcases exists_rationalMul_inverse_of_pos (V := V) hnPos with
      ⟨q, hqRat, hqPos, hqInv⟩
    rcases exists_unique_of_mem_function hInvFun m hmRange with
      ⟨c, hmcInv, hcUnique⟩
    let U : V := metricBall d X c (realOfRational q)
    have hpA' : ⟨m, n⟩ₖ ∈ A := by
      exact mem_prod_iff.mpr ⟨m, hmRange, n, hnDiff, rfl⟩
    refine ⟨U, ⟨hpA', c, ?_, q, hqRat, hqPos, ?_, ?_⟩, ?_⟩
    · simpa [einv] using hmcInv
    · simpa using hqInv
    · simp [U]
    intro W hW
    rcases hW with ⟨_, c', hmc'Inv, q', hq'Rat, _hq'Pos, hq'Inv, hWeq⟩
    have hmc'Inv' : ⟨m, c'⟩ₖ ∈ inverse e := by
      simpa [einv] using hmc'Inv
    have hc'c : c' = c := hcUnique c' hmc'Inv'
    have hq'q : q' = q :=
      rationalMul_inverse_unique (V := V)
        (rationalOfNat_mem_rationals (V := V) hnω) hq'Rat hqRat
        (by simpa using hq'Inv) hqInv
    simp [U, hWeq, hc'c, hq'q]
  have hGsubX : ∀ p U : V, G p U → U ⊆ X := by
    intro p U hGU
    rcases hGU with ⟨_, c, _hmcInv, q, _hqRat, _hqPos, _hqInv, hUeq⟩
    rw [hUeq]
    exact metricBall_subset d X c (realOfRational q)
  let H : V → Prop := fun z ↦
    ∃ p : V, ∃ U : V, G p U ∧ z = ⟨p, U⟩ₖ
  have hHdef : ℒₛₑₜ-predicate[V] H := by
    letI : ℒₛₑₜ-function₂[V] kpair := kpair.definable
    letI : ℒₛₑₜ-function₁[V] kpair.π₁ := kpair.π₁.definable
    letI : ℒₛₑₜ-function₁[V] kpair.π₂ := kpair.π₂.definable
    letI : ℒₛₑₜ-function₄[V] metricBall := metricBall.definable
    letI : ℒₛₑₜ-function₁[V] realOfRational := realOfRational.definable
    letI : ℒₛₑₜ-function₁[V] rationalOfNat := rationalOfNat.definable
    letI : ℒₛₑₜ-function₂[V] rationalMul := rationalMul.definable
    letI : ℒₛₑₜ-predicate[V] rationalPos := rationalPos.definable
    change ℒₛₑₜ-predicate[V] (fun z ↦
      ∃ p : V, ∃ U : V,
        (p ∈ A ∧
          ∃ c : V, ⟨kpair.π₁ p, c⟩ₖ ∈ einv ∧
            ∃ q : V, q ∈ (rationals : V) ∧ rationalPos q ∧
              rationalMul (rationalOfNat (kpair.π₂ p)) q = rationalOfNat (1 : V) ∧
              U = metricBall d X c (realOfRational q)) ∧
          z = ⟨p, U⟩ₖ)
    definability
  let F : V := sep (A ×ˢ ℘ X) H hHdef
  have hFGraph : ∀ p ∈ A, ∀ U, ⟨p, U⟩ₖ ∈ F ↔ G p U := by
    intro p hpA U
    constructor
    · intro hpU
      rcases mem_sep_iff.mp hpU with ⟨_, p', U', hG, hpair⟩
      rcases kpair_inj hpair with ⟨hleft, hright⟩
      subst hleft
      subst hright
      exact hG
    · intro hGU
      refine mem_sep_iff.mpr ⟨?_, p, U, hGU, rfl⟩
      exact mem_prod_iff.mpr ⟨p, hpA, U, by simpa using hGsubX p U hGU, rfl⟩
  let B : V := range F
  have hFmem : F ∈ (℘ X) ^ A := by
    apply mem_function.intro
    · intro z hz
      exact (mem_sep_iff.mp hz).1
    · intro p hpA
      rcases hGfun p hpA with ⟨U, hGU, hUnique⟩
      refine ⟨U, (hFGraph p hpA U).2 hGU, ?_⟩
      intro W hpW
      exact hUnique W ((hFGraph p hpA W).1 hpW)
  have hBcount : B ≤# (ω : V) := by
    simpa [B] using
      range_cardLE_omega_of_mem_function_subset_omega_prod (V := V) hAsub hFmem
  have hMetricBasisFor : IsBasisFor (metricTopologicalSpace d X) (metricBasis d X) := by
    refine ⟨by simpa using h.metricBasis_isBasis, ?_⟩
    simp [metricTopology]
  have hBopen : B ⊆ Topology.topology (metricTopologicalSpace d X) := by
    intro U hUB
    rcases mem_range_iff.mp hUB with ⟨p, hpU⟩
    have hpA : p ∈ A := by
      exact (mem_of_mem_functions hFmem hpU).1
    rcases (hFGraph p hpA U).1 hpU with
      ⟨_, c, hmcInv, q, hqRat, hqPos, _hqInv, hUeq⟩
    have hmcInv' : ⟨kpair.π₁ p, c⟩ₖ ∈ inverse e := by
      simpa [einv] using hmcInv
    have hcenterD : c ∈ D := (mem_of_mem_functions hInvFun hmcInv').2
    have hcenterX : c ∈ X := hDsubX _ hcenterD
    have hqRealPos : realLT realZero (realOfRational q) :=
      realOfRational_pos_of_rationalPos (V := V) hqPos
    have hBallBasis :
        metricBall d X c (realOfRational q) ∈ metricBasis d X :=
      metricBall_mem_basis (d := d) hcenterX hqRealPos
    have hOpen :
        metricBall d X c (realOfRational q) ∈
          Topology.topology (metricTopologicalSpace d X) := by
      rw [topology_metricTopologicalSpace, metricTopology]
      exact h.metricBasis_isBasis.mem_basisTopology hBallBasis
    simpa [hUeq] using hOpen
  have href :
      ∀ U : V, U ∈ metricBasis d X → ∀ x : V, x ∈ U →
        ∃ Z : V, Z ∈ B ∧ x ∈ Z ∧ Z ⊆ U := by
    intro U hU x hxU
    rcases (mem_metricBasis_iff (d := d) (X := X) (U := U)).mp hU with
      ⟨_hUsub, a, ha, ε, hε, rfl⟩
    rcases (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := x)).mp hxU with
      ⟨hxX, hax⟩
    let margin : V := realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))
    have hdax : d ‘ ⟨a, x⟩ₖ ∈ (reals : V) := h.value_mem_reals ha hxX
    have hmarginPos : realLT realZero margin := by
      dsimp [margin]
      exact (realLT_iff_realZero_LT_add_neg (V := V) hdax hε.2.1).1 hax
    let halfMargin : V := realMul margin (realHalf : V)
    have hhalfMarginPos : realLT realZero halfMargin := by
      dsimp [halfMargin]
      exact realMul_pos (V := V) hmarginPos (realHalf_pos (V := V))
    rcases exists_inv_nat_real_lt_of_pos (V := V) hhalfMarginPos with
      ⟨n, hnω, hn0, hnInvLt⟩
    have hnPos : rationalPos (rationalOfNat n) :=
      rationalOfNat_pos_of_mem_ω_ne_zero (V := V) hnω hn0
    rcases exists_rationalMul_inverse_of_pos (V := V) hnPos with
      ⟨q, hqRat, hqPos, hqInv⟩
    let r : V := realOfRational q
    have hrPos : realLT realZero r := by
      dsimp [r]
      exact realOfRational_pos_of_rationalPos (V := V) hqPos
    have hInvEq : realInv (realOfNat n) = r := by
      dsimp [r]
      rw [realOfNat]
      exact realInv_realOfRational_of_pos (V := V) hnPos hqRat hqInv
    have hrLtHalf : realLT r halfMargin := by
      simpa [hInvEq] using hnInvLt
    have hrrLtMargin : realLT (realAdd r r) margin :=
      realAdd_self_lt_of_lt_mul_half (V := V) hmarginPos (by simpa [halfMargin] using hrLtHalf)
    let W : V := metricBall d X x r
    have hWOpen : W ∈ Topology.topology (metricTopologicalSpace d X) := by
      rw [topology_metricTopologicalSpace, metricTopology]
      exact h.metricBasis_isBasis.mem_basisTopology
        (metricBall_mem_basis (d := d) hxX hrPos)
    have hxW : x ∈ W := by
      dsimp [W]
      exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := r) (y := x)).2
        ⟨hxX, by simpa [h.zero x hxX] using hrPos⟩
    have hN : IsNeighborhood (metricTopologicalSpace d X) x W :=
      IsNeighborhood.of_open (metricTopologicalSpace_isTopologicalSpace (V := V) h) hWOpen hxW
    rcases hDdense.meets_neighborhood (by simpa using hxX) hN with ⟨c, hc⟩
    rcases mem_inter_iff.mp hc with ⟨hcW, hcD⟩
    rcases (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := r) (y := c)).mp (by
      simpa [W] using hcW) with ⟨hcX, hxc⟩
    let m : V := e ‘ c
    let p : V := ⟨m, n⟩ₖ
    let Z : V := metricBall d X c r
    have hmRange : m ∈ range e := by
      dsimp [m]
      exact value_mem_range heFun hcD
    have hnDiff : n ∈ (ω : V) \ ({0} : V) := by
      refine mem_sdiff_iff.mpr ⟨hnω, ?_⟩
      intro hnSingleton
      exact hn0 (by simpa using hnSingleton)
    have hpA : p ∈ A := by
      dsimp [p, A]
      exact mem_prod_iff.mpr ⟨m, hmRange, n, hnDiff, rfl⟩
    have hmcInv : ⟨m, c⟩ₖ ∈ inverse e := by
      letI : IsFunction e := IsFunction.of_mem heFun
      have hcDom : c ∈ domain e := by
        simpa [domain_eq_of_mem_function heFun] using hcD
      have hcm : ⟨c, m⟩ₖ ∈ e := by
        exact (IsFunction.value_eq_iff_kpair_mem (f := e) (x := c) (y := m) hcDom).1 rfl
      exact kpair_mem_inverse_iff.mpr hcm
    have hGZ : G p Z := by
      refine ⟨hpA, c, ?_, q, hqRat, hqPos, ?_, ?_⟩
      · simpa [einv, p] using hmcInv
      · dsimp [p]
        simpa using hqInv
      · rfl
    have hpZF : ⟨p, Z⟩ₖ ∈ F := (hFGraph p hpA Z).2 hGZ
    have hZB : Z ∈ B := by
      exact mem_range_iff.mpr ⟨p, hpZF⟩
    have hxZ : x ∈ Z := by
      dsimp [Z]
      have hcx : realLT (d ‘ ⟨c, x⟩ₖ) r := by
        simpa [h.symmetry c hcX x hxX] using hxc
      exact (mem_metricBall_iff (d := d) (X := X) (x := c) (ε := r) (y := x)).2
        ⟨hxX, hcx⟩
    have hZsub : Z ⊆ metricBall d X a ε := by
      intro y hyZ
      rcases (mem_metricBall_iff (d := d) (X := X) (x := c) (ε := r) (y := y)).mp (by
        simpa [Z] using hyZ) with ⟨hyX, hcy⟩
      have hxyLE :
          realLE (d ‘ ⟨x, y⟩ₖ)
            (realAdd (d ‘ ⟨x, c⟩ₖ) (d ‘ ⟨c, y⟩ₖ)) :=
        h.triangle x hxX c hcX y hyX
      have hxc_cy_lt_rr :
          realLT (realAdd (d ‘ ⟨x, c⟩ₖ) (d ‘ ⟨c, y⟩ₖ)) (realAdd r r) := by
        have h₁ :
            realLT (realAdd (d ‘ ⟨x, c⟩ₖ) (d ‘ ⟨c, y⟩ₖ))
              (realAdd r (d ‘ ⟨c, y⟩ₖ)) :=
          realLT_add_right (V := V) hxc hcy.1
        have h₂ :
            realLT (realAdd r (d ‘ ⟨c, y⟩ₖ)) (realAdd r r) :=
          realLT_add_left (V := V) hrPos.2.1 hcy
        exact realLT_trans (V := V) h₁ h₂
      have hxyLtRR : realLT (d ‘ ⟨x, y⟩ₖ) (realAdd r r) :=
        realLT_of_realLE_of_realLT (V := V) hxyLE hxc_cy_lt_rr
      have hayLE :
          realLE (d ‘ ⟨a, y⟩ₖ)
            (realAdd (d ‘ ⟨a, x⟩ₖ) (d ‘ ⟨x, y⟩ₖ)) :=
        h.triangle a ha x hxX y hyX
      have hsumLt :
          realLT (realAdd (d ‘ ⟨a, x⟩ₖ) (d ‘ ⟨x, y⟩ₖ))
            (realAdd (d ‘ ⟨a, x⟩ₖ) (realAdd r r)) :=
        realLT_add_left (V := V) hdax hxyLtRR
      have hayLtSum : realLT (d ‘ ⟨a, y⟩ₖ)
          (realAdd (d ‘ ⟨a, x⟩ₖ) (realAdd r r)) :=
        realLT_of_realLE_of_realLT (V := V) hayLE hsumLt
      have hdax_margin_eq :
          realAdd (d ‘ ⟨a, x⟩ₖ) margin = ε := by
        have hnegdax : realNeg (d ‘ ⟨a, x⟩ₖ) ∈ (reals : V) :=
          realNeg_mem_reals (V := V) hdax
        calc
          realAdd (d ‘ ⟨a, x⟩ₖ) margin
              = realAdd (d ‘ ⟨a, x⟩ₖ)
                  (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))) := by rfl
          _ = realAdd (realAdd (d ‘ ⟨a, x⟩ₖ) ε)
                  (realNeg (d ‘ ⟨a, x⟩ₖ)) := by
                rw [← realAdd_assoc (V := V) hdax hε.2.1 hnegdax]
          _ = realAdd (realAdd ε (d ‘ ⟨a, x⟩ₖ))
                  (realNeg (d ‘ ⟨a, x⟩ₖ)) := by
                rw [realAdd_comm (V := V) hdax hε.2.1]
          _ = realAdd ε
                  (realAdd (d ‘ ⟨a, x⟩ₖ) (realNeg (d ‘ ⟨a, x⟩ₖ))) := by
                rw [realAdd_assoc (V := V) hε.2.1 hdax hnegdax]
          _ = realAdd ε realZero := by
                rw [realAdd_right_neg (V := V) hdax]
          _ = ε := by
                rw [realAdd_zero_right (V := V) hε.2.1]
      have hsumLtEps :
          realLT (realAdd (d ‘ ⟨a, x⟩ₖ) (realAdd r r)) ε := by
        have htmp :
            realLT (realAdd (d ‘ ⟨a, x⟩ₖ) (realAdd r r))
              (realAdd (d ‘ ⟨a, x⟩ₖ) margin) :=
          realLT_add_left (V := V) hdax hrrLtMargin
        simpa [hdax_margin_eq] using htmp
      have hay : realLT (d ‘ ⟨a, y⟩ₖ) ε :=
        realLT_trans (V := V) hayLtSum hsumLtEps
      exact (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := y)).2
        ⟨hyX, hay⟩
    exact ⟨Z, hZB, hxZ, hZsub⟩
  exact ⟨B, hBcount, hMetricBasisFor.refined hBopen href⟩

namespace Metric

/-- A set-theoretic metric space is encoded as the pair `(space, distance)`. -/
noncomputable def mk (X d : V) : V := ⟨X, d⟩ₖ

/-- The underlying set of a set-theoretic metric space. -/
noncomputable def space (M : V) : V := kpair.π₁ M

/-- The distance function of a set-theoretic metric space. -/
noncomputable def distance (M : V) : V := kpair.π₂ M

instance mk.definable : ℒₛₑₜ-function₂[V] mk := by
  simpa [mk] using (show ℒₛₑₜ-function₂[V] kpair from inferInstance)

instance space.definable : ℒₛₑₜ-function₁[V] space := by
  simpa [space] using (show ℒₛₑₜ-function₁[V] kpair.π₁ from inferInstance)

instance distance.definable : ℒₛₑₜ-function₁[V] distance := by
  simpa [distance] using (show ℒₛₑₜ-function₁[V] kpair.π₂ from inferInstance)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma space_mk (X d : V) : space (mk X d) = X := by
  simp [mk, space]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma distance_mk (X d : V) : distance (mk X d) = d := by
  simp [mk, distance]

/-- The topological space induced by the metric stored in `M`. -/
noncomputable def topologicalSpace (M : V) : V :=
  metricTopologicalSpace (distance M) (space M)

instance topologicalSpace.definable : ℒₛₑₜ-function₁[V] topologicalSpace := by
  change ℒₛₑₜ-function₁[V] (fun M ↦ metricTopologicalSpace (distance M) (space M))
  definability

end Metric

/-- The metric space obtained by equipping `X` with the discrete metric. -/
noncomputable def discreteMetricSpace (X : V) : V :=
  Metric.mk X (discreteMetric X)

instance discreteMetricSpace.definable : ℒₛₑₜ-function₁[V] discreteMetricSpace := by
  change ℒₛₑₜ-function₁[V] (fun X ↦ Metric.mk X (discreteMetric X))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.space_discreteMetricSpace (X : V) :
    Metric.space (discreteMetricSpace X) = X := by
  simp [discreteMetricSpace]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.distance_discreteMetricSpace (X : V) :
    Metric.distance (discreteMetricSpace X) = discreteMetric X := by
  simp [discreteMetricSpace]

lemma Metric.topologicalSpace_discreteMetricSpace (X : V) :
    Metric.topologicalSpace (discreteMetricSpace X) = discreteSpace X := by
  simp [Metric.topologicalSpace, discreteMetricSpace,
    discreteMetric_metricTopologicalSpace_eq (V := V) X]

/-- A set-theoretic metric space is a pair whose second coordinate is a metric on the first. -/
def IsMetricSpace (M : V) : Prop :=
  IsMetricOn (Metric.distance M) (Metric.space M)

instance IsMetricSpace.definable : ℒₛₑₜ-predicate[V] IsMetricSpace := by
  change ℒₛₑₜ-predicate[V] (fun M ↦ IsMetricOn (Metric.distance M) (Metric.space M))
  definability

namespace IsMetricSpace

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isMetricOn {M : V} (h : IsMetricSpace M) :
    IsMetricOn (Metric.distance M) (Metric.space M) := h

end IsMetricSpace

lemma discreteMetricSpace_isMetricSpace (X : V) :
    IsMetricSpace (discreteMetricSpace X) := by
  change IsMetricOn (Metric.distance (discreteMetricSpace X))
    (Metric.space (discreteMetricSpace X))
  rw [Metric.distance_discreteMetricSpace, Metric.space_discreteMetricSpace]
  exact discreteMetric_isMetricOn (V := V) X

/-- A sequence of metric spaces is a function with domain `ω` whose values are
literal metric-space pairs. -/
def IsMetricSpaceSequence (M : V) : Prop :=
  IsFunction M ∧
  domain M = (ω : V) ∧
  ∀ n : V, n ∈ (ω : V) →
    M ‘ n = Metric.mk (Metric.space (M ‘ n)) (Metric.distance (M ‘ n)) ∧
      IsMetricSpace (M ‘ n)

instance IsMetricSpaceSequence.definable : ℒₛₑₜ-predicate[V] IsMetricSpaceSequence := by
  letI : ℒₛₑₜ-function₂[V] value := value.definable
  change ℒₛₑₜ-predicate[V] (fun M ↦
    IsFunction M ∧
    domain M = (ω : V) ∧
    ∀ n : V, n ∈ (ω : V) →
      M ‘ n = Metric.mk (Metric.space (M ‘ n)) (Metric.distance (M ‘ n)) ∧
        IsMetricSpace (M ‘ n))
  definability

namespace IsMetricSpaceSequence

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isFunction {M : V} (h : IsMetricSpaceSequence M) : IsFunction M := h.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma domain_eq {M : V} (h : IsMetricSpaceSequence M) : domain M = (ω : V) := h.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma value_eq_mk {M n : V} (h : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    M ‘ n = Metric.mk (Metric.space (M ‘ n)) (Metric.distance (M ‘ n)) :=
  (h.2.2 n hn).1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma value_isMetricSpace {M n : V} (h : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    IsMetricSpace (M ‘ n) :=
  (h.2.2 n hn).2

omit [V ⊧ₘ* 𝗭𝗙] in
lemma value_isMetricOn {M n : V} (h : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
  (h.value_isMetricSpace hn).isMetricOn

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_function {M : V} (h : IsMetricSpaceSequence M) :
    M ∈ range M ^ (ω : V) := by
  letI : IsFunction M := h.isFunction
  simpa [h.domain_eq] using IsFunction.mem_function M

omit [V ⊧ₘ* 𝗭𝗙] in
lemma value_mem_range {M n : V} (h : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    M ‘ n ∈ range M :=
  SetTheory.value_mem_range h.mem_function hn

end IsMetricSpaceSequence

/-- The sequence of metric topologies induced by a sequence of metric spaces. -/
noncomputable def metricTopologicalSpaceSequence (M : V) : V := by
  classical
  let F : V → V := fun n ↦ Metric.topologicalSpace (M ‘ n)
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun n ↦ Metric.topologicalSpace (M ‘ n))
    definability
  exact Classical.choose <|
    replacement_graph_exists_on_of_definableFunction
      (X := (ω : V)) (F := F) hFdef

lemma metricTopologicalSpaceSequence_spec (M : V) :
    IsFunction (metricTopologicalSpaceSequence M) ∧
      domain (metricTopologicalSpaceSequence M) = (ω : V) ∧
      ∀ n ∈ (ω : V), ∀ y,
        ⟨n, y⟩ₖ ∈ metricTopologicalSpaceSequence M ↔
          y = Metric.topologicalSpace (M ‘ n) := by
  classical
  let F : V → V := fun n ↦ Metric.topologicalSpace (M ‘ n)
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun n ↦ Metric.topologicalSpace (M ‘ n))
    definability
  simpa [metricTopologicalSpaceSequence, F] using
    (Classical.choose_spec <|
      replacement_graph_exists_on_of_definableFunction
        (X := (ω : V)) (F := F) hFdef)

lemma metricTopologicalSpaceSequence_value (M n : V) (hn : n ∈ (ω : V)) :
    (metricTopologicalSpaceSequence M) ‘ n = Metric.topologicalSpace (M ‘ n) := by
  have hspec := metricTopologicalSpaceSequence_spec (V := V) M
  letI : IsFunction (metricTopologicalSpaceSequence M) := hspec.1
  have hdom : n ∈ domain (metricTopologicalSpaceSequence M) := by
    simpa [hspec.2.1] using hn
  exact (IsFunction.value_eq_iff_kpair_mem
    (f := metricTopologicalSpaceSequence M) (x := n)
    (y := Metric.topologicalSpace (M ‘ n)) hdom).2
      ((hspec.2.2 n hn (Metric.topologicalSpace (M ‘ n))).2 rfl)

lemma metricTopologicalSpaceSequence_space_value (M n : V) (hn : n ∈ (ω : V)) :
    Topology.space ((metricTopologicalSpaceSequence M) ‘ n) =
      Metric.space (M ‘ n) := by
  rw [metricTopologicalSpaceSequence_value (V := V) M n hn]
  simp [Metric.topologicalSpace]

lemma metricTopologicalSpaceSequence_topology_value (M n : V) (hn : n ∈ (ω : V)) :
    Topology.topology ((metricTopologicalSpaceSequence M) ‘ n) =
      metricTopology (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) := by
  rw [metricTopologicalSpaceSequence_value (V := V) M n hn]
  simp [Metric.topologicalSpace]

lemma metricTopologicalSpaceSequence_isTopologicalFamilyOn {M : V}
    (hM : IsMetricSpaceSequence M) :
    IsTopologicalFamilyOn (metricTopologicalSpaceSequence M) (ω : V) := by
  have hspec := metricTopologicalSpaceSequence_spec (V := V) M
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  intro n hn
  have hval : (metricTopologicalSpaceSequence M) ‘ n =
      Metric.topologicalSpace (M ‘ n) :=
    metricTopologicalSpaceSequence_value (V := V) M n hn
  constructor
  · rw [hval]
    simp [Metric.topologicalSpace, metricTopologicalSpace]
  · rw [hval]
    exact metricTopologicalSpace_isTopologicalSpace (V := V)
      (hM.value_isMetricOn hn)

/-- The union of the coordinate spaces in a sequence of metric spaces. -/
noncomputable def metricSequenceSpaceUnion (M : V) : V :=
  {x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range M ; ∃ n : V, n ∈ (ω : V) ∧ x ∈ Metric.space (M ‘ n)}

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricSequenceSpaceUnion_eq_iff {U M : V} :
    U = metricSequenceSpaceUnion M ↔
      ∀ x, x ∈ U ↔ x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range M ∧
        ∃ n : V, n ∈ (ω : V) ∧ x ∈ Metric.space (M ‘ n) := by
  constructor
  · intro h x
    simp [h, metricSequenceSpaceUnion]
  · intro h
    ext x
    exact (h x).trans <| by simp [metricSequenceSpaceUnion]

instance metricSequenceSpaceUnion_eq_definable :
    ℒₛₑₜ-relation[V] (fun U M ↦ U = metricSequenceSpaceUnion M) := by
  let R : V → V → Prop := fun U M ↦
    ∀ x, x ∈ U ↔ x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range M ∧
      ∃ n : V, n ∈ (ω : V) ∧ x ∈ Metric.space (M ‘ n)
  have hR : ℒₛₑₜ-relation[V] R := by
    letI : ℒₛₑₜ-function₁[V] range := range.definable
    letI : ℒₛₑₜ-function₁[V] sUnion := sUnion.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Metric.space := Metric.space.definable
    show ℒₛₑₜ-relation[V] (fun U M ↦
      ∀ x, x ∈ U ↔ x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range M ∧
        ∃ n : V, n ∈ (ω : V) ∧ x ∈ Metric.space (M ‘ n))
    definability
  have hEq : (fun U M ↦ U = metricSequenceSpaceUnion M) = R := by
    funext U M
    exact propext metricSequenceSpaceUnion_eq_iff
  exact hEq ▸ hR

instance metricSequenceSpaceUnion.definable : ℒₛₑₜ-function₁[V] metricSequenceSpaceUnion :=
  metricSequenceSpaceUnion_eq_definable

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_metricSequenceSpaceUnion_iff {M x : V} :
    x ∈ metricSequenceSpaceUnion M ↔
      x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range M ∧ ∃ n : V, n ∈ (ω : V) ∧ x ∈ Metric.space (M ‘ n) := by
  simp [metricSequenceSpaceUnion]

namespace IsMetricSpaceSequence

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_metricSequenceSpaceUnion {M n x : V} (h : IsMetricSpaceSequence M)
    (hn : n ∈ (ω : V)) (hx : x ∈ Metric.space (M ‘ n)) :
    x ∈ metricSequenceSpaceUnion M := by
  refine (mem_metricSequenceSpaceUnion_iff (M := M) (x := x)).2 ?_
  refine ⟨?_, n, hn, hx⟩
  have hMnR : M ‘ n ∈ range M := h.value_mem_range hn
  have hSingleton : ({Metric.space (M ‘ n)} : V) ∈ ⋃ˢ range M := by
    refine mem_sUnion_iff.mpr ⟨M ‘ n, hMnR, ?_⟩
    rw [h.value_eq_mk hn]
    have hmem :
        ({Metric.space (Metric.mk (Metric.space (M ‘ n)) (Metric.distance (M ‘ n)))} : V) ∈
          ({ {Metric.space (M ‘ n)}, {Metric.space (M ‘ n), Metric.distance (M ‘ n)} } : V) := by
      simp [Metric.mk, Metric.space]
    simpa [Metric.mk, kpair] using hmem
  have hSpace : Metric.space (M ‘ n) ∈ ⋃ˢ ⋃ˢ range M := by
    refine mem_sUnion_iff.mpr ⟨{Metric.space (M ‘ n)}, hSingleton, by simp⟩
  exact mem_sUnion_iff.mpr ⟨Metric.space (M ‘ n), hSpace, hx⟩

end IsMetricSpaceSequence

lemma metricTopologicalSpaceSequence_indexedSpaceUnion_eq {M : V}
    (hM : IsMetricSpaceSequence M) :
    indexedSpaceUnion (metricTopologicalSpaceSequence M) (ω : V) =
      metricSequenceSpaceUnion M := by
  let F : V := metricTopologicalSpaceSequence M
  have hF : IsTopologicalFamilyOn F (ω : V) :=
    metricTopologicalSpaceSequence_isTopologicalFamilyOn (V := V) hM
  ext x
  constructor
  · intro hx
    rcases (mem_indexedSpaceUnion_iff (F := F) (I := (ω : V)) (x := x)).mp hx with
      ⟨_hxBig, n, hn, hxSpace⟩
    have hxMetric : x ∈ Metric.space (M ‘ n) := by
      simpa [F, metricTopologicalSpaceSequence_space_value (V := V) M n hn] using hxSpace
    exact hM.mem_metricSequenceSpaceUnion hn hxMetric
  · intro hx
    rcases (mem_metricSequenceSpaceUnion_iff (M := M) (x := x)).mp hx with
      ⟨_hxBig, n, hn, hxMetric⟩
    have hxSpace : x ∈ Topology.space (F ‘ n) := by
      simpa [F, metricTopologicalSpaceSequence_space_value (V := V) M n hn] using hxMetric
    exact hF.mem_indexedSpaceUnion hn hxSpace

/-- The carrier of the countable product of a metric-space sequence. -/
noncomputable def metricSequenceProductCarrier (M : V) : V :=
  {f ∈ metricSequenceSpaceUnion M ^ (ω : V) ;
    ∀ n : V, n ∈ (ω : V) → f ‘ n ∈ Metric.space (M ‘ n)}

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricSequenceProductCarrier_eq_iff {P M : V} :
    P = metricSequenceProductCarrier M ↔
      ∀ f, f ∈ P ↔
        f ∈ metricSequenceSpaceUnion M ^ (ω : V) ∧
          ∀ n : V, n ∈ (ω : V) → f ‘ n ∈ Metric.space (M ‘ n) := by
  constructor
  · intro h f
    simp [h, metricSequenceProductCarrier]
  · intro h
    ext f
    exact (h f).trans <| by simp [metricSequenceProductCarrier]

instance metricSequenceProductCarrier_eq_definable :
    ℒₛₑₜ-relation[V] (fun P M ↦ P = metricSequenceProductCarrier M) := by
  let R : V → V → Prop := fun P M ↦
    ∀ f, f ∈ P ↔
      f ∈ metricSequenceSpaceUnion M ^ (ω : V) ∧
        ∀ n : V, n ∈ (ω : V) → f ‘ n ∈ Metric.space (M ‘ n)
  have hR : ℒₛₑₜ-relation[V] R := by
    letI : ℒₛₑₜ-function₁[V] metricSequenceSpaceUnion := metricSequenceSpaceUnion.definable
    letI : ℒₛₑₜ-function₂[V] (· ^ ·) := function.definable
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    letI : ℒₛₑₜ-function₁[V] Metric.space := Metric.space.definable
    show ℒₛₑₜ-relation[V] (fun P M ↦
      ∀ f, f ∈ P ↔
        f ∈ metricSequenceSpaceUnion M ^ (ω : V) ∧
          ∀ n : V, n ∈ (ω : V) → f ‘ n ∈ Metric.space (M ‘ n))
    definability
  have hEq : (fun P M ↦ P = metricSequenceProductCarrier M) = R := by
    funext P M
    exact propext metricSequenceProductCarrier_eq_iff
  exact hEq ▸ hR

instance metricSequenceProductCarrier.definable : ℒₛₑₜ-function₁[V] metricSequenceProductCarrier :=
  metricSequenceProductCarrier_eq_definable

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_metricSequenceProductCarrier_iff {M f : V} :
    f ∈ metricSequenceProductCarrier M ↔
      f ∈ metricSequenceSpaceUnion M ^ (ω : V) ∧
        ∀ n : V, n ∈ (ω : V) → f ‘ n ∈ Metric.space (M ‘ n) := by
  simp [metricSequenceProductCarrier]

namespace MetricSequenceProductCarrier

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_function {M f : V} (hf : f ∈ metricSequenceProductCarrier M) :
    f ∈ metricSequenceSpaceUnion M ^ (ω : V) :=
  (mem_metricSequenceProductCarrier_iff (M := M) (f := f)).mp hf |>.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma value_mem_space {M f n : V} (hf : f ∈ metricSequenceProductCarrier M)
    (hn : n ∈ (ω : V)) :
    f ‘ n ∈ Metric.space (M ‘ n) :=
  (mem_metricSequenceProductCarrier_iff (M := M) (f := f)).mp hf |>.2 n hn

end MetricSequenceProductCarrier

lemma metricSequenceProductCarrier_eq_productSpace_metricTopologicalSpaceSequence {M : V}
    (hM : IsMetricSpaceSequence M) :
    metricSequenceProductCarrier M =
      productSpace (metricTopologicalSpaceSequence M) (ω : V) := by
  let F : V := metricTopologicalSpaceSequence M
  have hUnion :
      indexedSpaceUnion F (ω : V) = metricSequenceSpaceUnion M := by
    simpa [F] using metricTopologicalSpaceSequence_indexedSpaceUnion_eq (V := V) hM
  ext f
  constructor
  · intro hf
    rcases (mem_metricSequenceProductCarrier_iff (M := M) (f := f)).mp hf with
      ⟨hfFun, hfCoord⟩
    refine (mem_productSpace_iff (F := F) (I := (ω : V)) (f := f)).2 ?_
    refine ⟨?_, ?_⟩
    · simpa [hUnion] using hfFun
    · intro n hn
      simpa [F, metricTopologicalSpaceSequence_space_value (V := V) M n hn]
        using hfCoord n hn
  · intro hf
    rcases (mem_productSpace_iff (F := F) (I := (ω : V)) (f := f)).mp hf with
      ⟨hfFun, hfCoord⟩
    refine (mem_metricSequenceProductCarrier_iff (M := M) (f := f)).2 ?_
    refine ⟨?_, ?_⟩
    · simpa [hUnion] using hfFun
    · intro n hn
      simpa [F, metricTopologicalSpaceSequence_space_value (V := V) M n hn]
        using hfCoord n hn

/-- The bounded distance contributed by coordinate `n` in a product. -/
noncomputable def metricSequenceProductCoordinateDistance (M f g n : V) : V :=
  realMin ((Metric.distance (M ‘ n)) ‘ ⟨f ‘ n, g ‘ n⟩ₖ) (realOne : V)

instance metricSequenceProductCoordinateDistance.definable :
    ℒₛₑₜ-function₄[V] metricSequenceProductCoordinateDistance := by
  change ℒₛₑₜ-function₄[V] (fun M f g n ↦
    realMin ((Metric.distance (M ‘ n)) ‘ ⟨f ‘ n, g ‘ n⟩ₖ) (realOne : V))
  definability

lemma metricSequenceProductCoordinateDistance_mem_reals {M f g n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hn : n ∈ (ω : V)) :
    metricSequenceProductCoordinateDistance M f g n ∈ (reals : V) := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hfn : f ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hgn : g ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hg hn
  exact realMin_mem_reals (V := V) (hMetric.value_mem_reals hfn hgn)
    (realOne_mem_reals (V := V))

lemma metricSequenceProductCoordinateDistance_nonneg {M f g n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hn : n ∈ (ω : V)) :
    realLE realZero (metricSequenceProductCoordinateDistance M f g n) := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hfn : f ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hgn : g ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hg hn
  exact realMin_nonneg (V := V) (hMetric.nonneg (f ‘ n) hfn (g ‘ n) hgn)
    (realZero_le_realOne (V := V))

lemma metricSequenceProductCoordinateDistance_le_one {M f g n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hn : n ∈ (ω : V)) :
    realLE (metricSequenceProductCoordinateDistance M f g n) (realOne : V) := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hfn : f ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hgn : g ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hg hn
  exact realMin_le_right (V := V) (hMetric.value_mem_reals hfn hgn)
    (realOne_mem_reals (V := V))

lemma metricSequenceProductCoordinateDistance_self {M f n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hn : n ∈ (ω : V)) :
    metricSequenceProductCoordinateDistance M f f n = realZero := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hfn : f ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hb : IsMetricOn
      (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
      (Metric.space (M ‘ n)) :=
    boundedMetric_isMetricOn (V := V) hMetric
  simpa [metricSequenceProductCoordinateDistance,
    boundedMetric_value (V := V) hMetric hfn hfn] using
    hb.zero (f ‘ n) hfn

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricSequenceProductCoordinateDistance_symmetry {M f g n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hn : n ∈ (ω : V)) :
    metricSequenceProductCoordinateDistance M f g n =
      metricSequenceProductCoordinateDistance M g f n := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hfn : f ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hgn : g ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hg hn
  simp [metricSequenceProductCoordinateDistance, hMetric.symmetry (f ‘ n) hfn (g ‘ n) hgn]

lemma metricSequenceProductCoordinateDistance_eq_zero_values_eq {M f g n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hn : n ∈ (ω : V))
    (hzero : metricSequenceProductCoordinateDistance M f g n = realZero) :
    f ‘ n = g ‘ n := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hfn : f ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hgn : g ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hg hn
  have hb : IsMetricOn
      (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
      (Metric.space (M ‘ n)) :=
    boundedMetric_isMetricOn (V := V) hMetric
  apply hb.eq_of_zero (f ‘ n) hfn (g ‘ n) hgn
  simpa [metricSequenceProductCoordinateDistance,
    boundedMetric_value (V := V) hMetric hfn hgn] using hzero

lemma metricSequenceProductCoordinateDistance_triangle {M f g k n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hk : k ∈ metricSequenceProductCarrier M)
    (hn : n ∈ (ω : V)) :
    realLE (metricSequenceProductCoordinateDistance M f k n)
      (realAdd (metricSequenceProductCoordinateDistance M f g n)
        (metricSequenceProductCoordinateDistance M g k n)) := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hfn : f ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hgn : g ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hg hn
  have hkn : k ‘ n ∈ Metric.space (M ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hk hn
  have hb : IsMetricOn
      (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
      (Metric.space (M ‘ n)) :=
    boundedMetric_isMetricOn (V := V) hMetric
  simpa [metricSequenceProductCoordinateDistance,
    boundedMetric_value (V := V) hMetric hfn hkn,
    boundedMetric_value (V := V) hMetric hfn hgn,
    boundedMetric_value (V := V) hMetric hgn hkn] using
    hb.triangle (f ‘ n) hfn (g ‘ n) hgn (k ‘ n) hkn

/-- The set of all bounded coordinate distances between two product points. -/
noncomputable def metricSequenceProductDistanceSet (M f g : V) : V :=
  {r ∈ (reals : V) ;
    ∃ n : V, n ∈ (ω : V) ∧ r = metricSequenceProductCoordinateDistance M f g n}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_metricSequenceProductDistanceSet_iff {M f g r : V} :
    r ∈ metricSequenceProductDistanceSet M f g ↔
      r ∈ (reals : V) ∧
        ∃ n : V, n ∈ (ω : V) ∧ r = metricSequenceProductCoordinateDistance M f g n := by
  simp [metricSequenceProductDistanceSet]

lemma metricSequenceProductCoordinateDistance_mem_distanceSet {M f g n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hn : n ∈ (ω : V)) :
    metricSequenceProductCoordinateDistance M f g n ∈
      metricSequenceProductDistanceSet M f g := by
  exact (mem_metricSequenceProductDistanceSet_iff
    (M := M) (f := f) (g := g)
    (r := metricSequenceProductCoordinateDistance M f g n)).2
      ⟨metricSequenceProductCoordinateDistance_mem_reals (V := V) hM hf hg hn,
        n, hn, rfl⟩

lemma metricSequenceProductDistanceSet_nonempty {M f g : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) :
    ∃ r : V, r ∈ metricSequenceProductDistanceSet M f g :=
  ⟨metricSequenceProductCoordinateDistance M f g (0 : V),
    metricSequenceProductCoordinateDistance_mem_distanceSet (V := V)
      hM hf hg zero_mem_ω⟩

lemma metricSequenceProductDistanceSet_upperBound_one {M f g : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) :
    IsUpperBound (metricSequenceProductDistanceSet M f g) (realOne : V) := by
  refine ⟨realOne_mem_reals (V := V), ?_⟩
  intro r hr
  rcases (mem_metricSequenceProductDistanceSet_iff (M := M) (f := f) (g := g) (r := r)).mp hr with
    ⟨_hr, n, hn, rfl⟩
  exact metricSequenceProductCoordinateDistance_le_one (V := V) hM hf hg hn

lemma metricSequenceProductDistanceSet_sUnion_mem_reals {M f g : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) :
    ⋃ˢ metricSequenceProductDistanceSet M f g ∈ (reals : V) :=
  sUnion_mem_reals_of_exists_mem_of_isUpperBound (V := V)
    (metricSequenceProductDistanceSet_nonempty (V := V) hM hf hg)
    (metricSequenceProductDistanceSet_upperBound_one (V := V) hM hf hg)

lemma metricSequenceProductCoordinateDistance_le_sUnion {M f g n : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) (hn : n ∈ (ω : V)) :
    realLE (metricSequenceProductCoordinateDistance M f g n)
      (⋃ˢ metricSequenceProductDistanceSet M f g) :=
  realLE_sUnion_of_mem (V := V)
    (metricSequenceProductDistanceSet_nonempty (V := V) hM hf hg)
    (metricSequenceProductDistanceSet_upperBound_one (V := V) hM hf hg)
    (metricSequenceProductCoordinateDistance_mem_distanceSet (V := V) hM hf hg hn)

/-- The sup metric on the product carrier, using bounded coordinate distances. -/
noncomputable def metricSequenceProductDistance (M : V) : V :=
  {p ∈ (metricSequenceProductCarrier M ×ˢ metricSequenceProductCarrier M) ×ˢ (reals : V) ;
    ∃ f : V, f ∈ metricSequenceProductCarrier M ∧
      ∃ g : V, g ∈ metricSequenceProductCarrier M ∧
        ∃ A : V,
          (∀ r : V, r ∈ A ↔
            r ∈ (reals : V) ∧
              ∃ n : V, n ∈ (ω : V) ∧
                r = metricSequenceProductCoordinateDistance M f g n) ∧
          p = ⟨⟨f, g⟩ₖ, ⋃ˢ A⟩ₖ}

lemma metricSequenceProductDistance_pair_mem {M f g : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) :
    ⟨⟨f, g⟩ₖ, ⋃ˢ metricSequenceProductDistanceSet M f g⟩ₖ ∈
      metricSequenceProductDistance M := by
  have hfg : ⟨f, g⟩ₖ ∈
      metricSequenceProductCarrier M ×ˢ metricSequenceProductCarrier M := by
    simpa [kpair_mem_iff] using And.intro hf hg
  have hdist : ⋃ˢ metricSequenceProductDistanceSet M f g ∈ (reals : V) :=
    metricSequenceProductDistanceSet_sUnion_mem_reals (V := V) hM hf hg
  have hp :
      ⟨⟨f, g⟩ₖ, ⋃ˢ metricSequenceProductDistanceSet M f g⟩ₖ ∈
          (metricSequenceProductCarrier M ×ˢ metricSequenceProductCarrier M) ×ˢ (reals : V) ∧
        ∃ f' : V, f' ∈ metricSequenceProductCarrier M ∧
          ∃ g' : V, g' ∈ metricSequenceProductCarrier M ∧
            ∃ A : V,
              (∀ r : V, r ∈ A ↔
                r ∈ (reals : V) ∧
                  ∃ n : V, n ∈ (ω : V) ∧
                    r = metricSequenceProductCoordinateDistance M f' g' n) ∧
                ⟨⟨f, g⟩ₖ, ⋃ˢ metricSequenceProductDistanceSet M f g⟩ₖ =
                ⟨⟨f', g'⟩ₖ, ⋃ˢ A⟩ₖ := by
    refine ⟨?_, f, hf, g, hg, metricSequenceProductDistanceSet M f g, ?_, rfl⟩
    · simpa [kpair_mem_iff] using And.intro hfg hdist
    · intro r
      exact mem_metricSequenceProductDistanceSet_iff (M := M) (f := f) (g := g) (r := r)
  simpa [metricSequenceProductDistance] using hp

lemma metricSequenceProductDistance_mem_function {M : V}
    (hM : IsMetricSpaceSequence M) :
    metricSequenceProductDistance M ∈
      (reals : V) ^ (metricSequenceProductCarrier M ×ˢ metricSequenceProductCarrier M) := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    have hp' :
        p ∈ (metricSequenceProductCarrier M ×ˢ metricSequenceProductCarrier M) ×ˢ (reals : V) ∧
          ∃ f : V, f ∈ metricSequenceProductCarrier M ∧
            ∃ g : V, g ∈ metricSequenceProductCarrier M ∧
              ∃ A : V,
                (∀ r : V, r ∈ A ↔
                  r ∈ (reals : V) ∧
                    ∃ n : V, n ∈ (ω : V) ∧
                      r = metricSequenceProductCoordinateDistance M f g n) ∧
                p = ⟨⟨f, g⟩ₖ, ⋃ˢ A⟩ₖ := by
      simpa [metricSequenceProductDistance] using hp
    exact hp'.1
  · intro q hq
    rcases mem_prod_iff.mp hq with ⟨f, hf, g, hg, rfl⟩
    refine ExistsUnique.intro (⋃ˢ metricSequenceProductDistanceSet M f g)
      (metricSequenceProductDistance_pair_mem (V := V) hM hf hg) ?_
    intro z hz
    have hz' :
        ∃ f' : V, f' ∈ metricSequenceProductCarrier M ∧
          ∃ g' : V, g' ∈ metricSequenceProductCarrier M ∧
            ∃ A : V,
              (∀ r : V, r ∈ A ↔
                r ∈ (reals : V) ∧
                  ∃ n : V, n ∈ (ω : V) ∧
                    r = metricSequenceProductCoordinateDistance M f' g' n) ∧
              ⟨⟨f, g⟩ₖ, z⟩ₖ = ⟨⟨f', g'⟩ₖ, ⋃ˢ A⟩ₖ := by
      have hmem :
          ⟨⟨f, g⟩ₖ, z⟩ₖ ∈
              (metricSequenceProductCarrier M ×ˢ metricSequenceProductCarrier M) ×ˢ (reals : V) ∧
            ∃ f' : V, f' ∈ metricSequenceProductCarrier M ∧
              ∃ g' : V, g' ∈ metricSequenceProductCarrier M ∧
                ∃ A : V,
                  (∀ r : V, r ∈ A ↔
                    r ∈ (reals : V) ∧
                      ∃ n : V, n ∈ (ω : V) ∧
                        r = metricSequenceProductCoordinateDistance M f' g' n) ∧
                  ⟨⟨f, g⟩ₖ, z⟩ₖ = ⟨⟨f', g'⟩ₖ, ⋃ˢ A⟩ₖ := by
        simpa [metricSequenceProductDistance] using hz
      exact hmem.2
    rcases hz' with ⟨f', _hf', g', _hg', A, hA, hpEq⟩
    rcases kpair_inj hpEq with ⟨hfgEq, hzEq⟩
    rcases kpair_inj hfgEq with ⟨hfEq, hgEq⟩
    have hAeq : A = metricSequenceProductDistanceSet M f' g' := by
      ext r
      exact (hA r).trans
        (mem_metricSequenceProductDistanceSet_iff (M := M) (f := f') (g := g') (r := r)).symm
    simpa [hfEq.symm, hgEq.symm, hAeq] using hzEq

lemma metricSequenceProductDistance_value {M f g : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) :
    (metricSequenceProductDistance M) ‘ ⟨f, g⟩ₖ =
      ⋃ˢ metricSequenceProductDistanceSet M f g :=
  value_eq_of_kpair_mem (metricSequenceProductDistance_mem_function (V := V) hM)
    (metricSequenceProductDistance_pair_mem (V := V) hM hf hg)

lemma metricSequenceProductDistanceSet_self_upperBound_zero {M f : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M) :
    IsUpperBound (metricSequenceProductDistanceSet M f f) realZero := by
  refine ⟨realZero_mem_reals, ?_⟩
  intro r hr
  rcases (mem_metricSequenceProductDistanceSet_iff (M := M) (f := f) (g := f) (r := r)).mp hr with
    ⟨_hr, n, hn, rfl⟩
  rw [metricSequenceProductCoordinateDistance_self (V := V) hM hf hn]
  exact realLE_refl (V := V) realZero_mem_reals

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricSequenceProductDistanceSet_symmetry {M f g : V}
    (hM : IsMetricSpaceSequence M) (hf : f ∈ metricSequenceProductCarrier M)
    (hg : g ∈ metricSequenceProductCarrier M) :
    metricSequenceProductDistanceSet M f g = metricSequenceProductDistanceSet M g f := by
  ext r
  constructor
  · intro hr
    rcases (mem_metricSequenceProductDistanceSet_iff (M := M) (f := f) (g := g) (r := r)).mp hr with
      ⟨hrReal, n, hn, hrEq⟩
    refine (mem_metricSequenceProductDistanceSet_iff (M := M) (f := g) (g := f) (r := r)).2 ?_
    refine ⟨hrReal, n, hn, ?_⟩
    rw [hrEq, metricSequenceProductCoordinateDistance_symmetry (V := V) hM hf hg hn]
  · intro hr
    rcases (mem_metricSequenceProductDistanceSet_iff (M := M) (f := g) (g := f) (r := r)).mp hr with
      ⟨hrReal, n, hn, hrEq⟩
    refine (mem_metricSequenceProductDistanceSet_iff (M := M) (f := f) (g := g) (r := r)).2 ?_
    refine ⟨hrReal, n, hn, ?_⟩
    rw [hrEq, metricSequenceProductCoordinateDistance_symmetry (V := V) hM hg hf hn]

lemma metricSequenceProductDistance_isMetricOn {M : V}
    (hM : IsMetricSpaceSequence M) :
    IsMetricOn (metricSequenceProductDistance M) (metricSequenceProductCarrier M) := by
  refine ⟨metricSequenceProductDistance_mem_function (V := V) hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rw [metricSequenceProductDistance_value (V := V) hM hf hf]
    apply realLE_antisymm (V := V)
    · exact sUnion_realLE_of_isUpperBound (V := V)
        (metricSequenceProductDistanceSet_nonempty (V := V) hM hf hf)
        (metricSequenceProductDistanceSet_self_upperBound_zero (V := V) hM hf)
    · have hcoord :
          realLE (metricSequenceProductCoordinateDistance M f f (0 : V))
            (⋃ˢ metricSequenceProductDistanceSet M f f) :=
        metricSequenceProductCoordinateDistance_le_sUnion (V := V) hM hf hf zero_mem_ω
      simpa [metricSequenceProductCoordinateDistance_self (V := V) hM hf zero_mem_ω] using hcoord
  · intro f hf g hg
    rw [metricSequenceProductDistance_value (V := V) hM hf hg,
      metricSequenceProductDistance_value (V := V) hM hg hf,
      metricSequenceProductDistanceSet_symmetry (V := V) hM hf hg]
  · intro f hf g hg hzero
    have hfFun : f ∈ metricSequenceSpaceUnion M ^ (ω : V) :=
      MetricSequenceProductCarrier.mem_function hf
    have hgFun : g ∈ metricSequenceSpaceUnion M ^ (ω : V) :=
      MetricSequenceProductCarrier.mem_function hg
    apply function_ext hfFun hgFun
    intro n hn y hy hnyf
    have hvalF : f ‘ n = y := value_eq_of_kpair_mem hfFun hnyf
    have hcoordEq : f ‘ n = g ‘ n := by
      have hcoord_le_sup :
          realLE (metricSequenceProductCoordinateDistance M f g n)
            (⋃ˢ metricSequenceProductDistanceSet M f g) :=
        metricSequenceProductCoordinateDistance_le_sUnion (V := V) hM hf hg hn
      have hcoord_le_zero :
          realLE (metricSequenceProductCoordinateDistance M f g n) realZero := by
        have hsup_zero : ⋃ˢ metricSequenceProductDistanceSet M f g = realZero := by
          simpa [metricSequenceProductDistance_value (V := V) hM hf hg] using hzero
        simpa [hsup_zero] using hcoord_le_sup
      have hzero_le_coord :
          realLE realZero (metricSequenceProductCoordinateDistance M f g n) :=
        metricSequenceProductCoordinateDistance_nonneg (V := V) hM hf hg hn
      have hcoordZero :
          metricSequenceProductCoordinateDistance M f g n = realZero :=
        realLE_antisymm (V := V) hcoord_le_zero hzero_le_coord
      exact metricSequenceProductCoordinateDistance_eq_zero_values_eq (V := V)
        hM hf hg hn hcoordZero
    have hvalG : g ‘ n = y := by
      rw [← hvalF, hcoordEq]
    letI : IsFunction g := IsFunction.of_mem hgFun
    have hdomG : domain g = (ω : V) := domain_eq_of_mem_function hgFun
    exact (IsFunction.value_eq_iff_kpair_mem (f := g) (x := n) (y := y)
      (by simpa [hdomG] using hn)).mp hvalG
  · intro f hf g hg
    have hcoord :
        realLE (metricSequenceProductCoordinateDistance M f g (0 : V))
          (⋃ˢ metricSequenceProductDistanceSet M f g) :=
      metricSequenceProductCoordinateDistance_le_sUnion (V := V) hM hf hg zero_mem_ω
    have hnonneg :
        realLE realZero (metricSequenceProductCoordinateDistance M f g (0 : V)) :=
      metricSequenceProductCoordinateDistance_nonneg (V := V) hM hf hg zero_mem_ω
    rw [metricSequenceProductDistance_value (V := V) hM hf hg]
    exact realLE_trans (V := V) hnonneg hcoord
  · intro f hf g hg k hk
    rw [metricSequenceProductDistance_value (V := V) hM hf hk,
      metricSequenceProductDistance_value (V := V) hM hf hg,
      metricSequenceProductDistance_value (V := V) hM hg hk]
    let Sfk : V := metricSequenceProductDistanceSet M f k
    let Sfg : V := metricSequenceProductDistanceSet M f g
    let Sgk : V := metricSequenceProductDistanceSet M g k
    have hSfgReal : ⋃ˢ Sfg ∈ (reals : V) := by
      dsimp [Sfg]
      exact metricSequenceProductDistanceSet_sUnion_mem_reals (V := V) hM hf hg
    have hSgkReal : ⋃ˢ Sgk ∈ (reals : V) := by
      dsimp [Sgk]
      exact metricSequenceProductDistanceSet_sUnion_mem_reals (V := V) hM hg hk
    have hsumUpper : IsUpperBound Sfk (realAdd (⋃ˢ Sfg) (⋃ˢ Sgk)) := by
      refine ⟨realAdd_mem_reals (V := V) hSfgReal hSgkReal, ?_⟩
      intro r hr
      dsimp [Sfk] at hr
      rcases (mem_metricSequenceProductDistanceSet_iff (M := M) (f := f) (g := k) (r := r)).mp hr with
        ⟨_hrReal, n, hn, rfl⟩
      have htri :
          realLE (metricSequenceProductCoordinateDistance M f k n)
            (realAdd (metricSequenceProductCoordinateDistance M f g n)
              (metricSequenceProductCoordinateDistance M g k n)) :=
        metricSequenceProductCoordinateDistance_triangle (V := V) hM hf hg hk hn
      have hfg_le :
          realLE (metricSequenceProductCoordinateDistance M f g n) (⋃ˢ Sfg) := by
        dsimp [Sfg]
        exact metricSequenceProductCoordinateDistance_le_sUnion (V := V) hM hf hg hn
      have hgk_le :
          realLE (metricSequenceProductCoordinateDistance M g k n) (⋃ˢ Sgk) := by
        dsimp [Sgk]
        exact metricSequenceProductCoordinateDistance_le_sUnion (V := V) hM hg hk hn
      have hcoord_gk_real :
          metricSequenceProductCoordinateDistance M g k n ∈ (reals : V) :=
        metricSequenceProductCoordinateDistance_mem_reals (V := V) hM hg hk hn
      have hsum₁ :
          realLE
            (realAdd (metricSequenceProductCoordinateDistance M f g n)
              (metricSequenceProductCoordinateDistance M g k n))
            (realAdd (⋃ˢ Sfg)
              (metricSequenceProductCoordinateDistance M g k n)) :=
        realLE_add_right (V := V) hfg_le hcoord_gk_real
      have hsum₂ :
          realLE
            (realAdd (⋃ˢ Sfg)
              (metricSequenceProductCoordinateDistance M g k n))
            (realAdd (⋃ˢ Sfg) (⋃ˢ Sgk)) :=
        realLE_add_left (V := V) hSfgReal hgk_le
      exact realLE_trans (V := V) htri (realLE_trans (V := V) hsum₁ hsum₂)
    dsimp [Sfk, Sfg, Sgk] at hsumUpper
    exact sUnion_realLE_of_isUpperBound (V := V)
      (metricSequenceProductDistanceSet_nonempty (V := V) hM hf hk) hsumUpper

/-- The countable product of a sequence of metric spaces, equipped with the sup
of bounded coordinate metrics. -/
noncomputable def metricSequenceProduct (M : V) : V :=
  Metric.mk (metricSequenceProductCarrier M) (metricSequenceProductDistance M)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.space_metricSequenceProduct (M : V) :
    Metric.space (metricSequenceProduct M) = metricSequenceProductCarrier M := by
  simp [metricSequenceProduct]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.distance_metricSequenceProduct (M : V) :
    Metric.distance (metricSequenceProduct M) = metricSequenceProductDistance M := by
  simp [metricSequenceProduct]

lemma metricSequenceProduct_isMetricSpace {M : V} (hM : IsMetricSpaceSequence M) :
    IsMetricSpace (metricSequenceProduct M) := by
  change IsMetricOn (Metric.distance (metricSequenceProduct M))
    (Metric.space (metricSequenceProduct M))
  simpa [metricSequenceProduct] using
    metricSequenceProductDistance_isMetricOn (V := V) hM

lemma realInv_le_realInv_of_realLE_pos {x y : V}
    (hxPos : realLT realZero x) (hyPos : realLT realZero y)
    (hxy : realLE x y) :
    realLE (realInv y) (realInv x) := by
  have hx : x ∈ (reals : V) := hxPos.2.1
  have hy : y ∈ (reals : V) := hyPos.2.1
  have hxNe : x ≠ realZero := real_ne_zero_of_pos (V := V) hxPos
  have hyNe : y ≠ realZero := real_ne_zero_of_pos (V := V) hyPos
  have hinvxPos : realLT realZero (realInv x) := realInv_pos (V := V) hxPos
  have hinvyPos : realLT realZero (realInv y) := realInv_pos (V := V) hyPos
  have hinvx : realInv x ∈ (reals : V) := hinvxPos.2.1
  have hinvy : realInv y ∈ (reals : V) := hinvyPos.2.1
  have h₁ :
      realLE (realMul (realInv x) x) (realMul (realInv x) y) :=
    realLE_mul_left_of_pos (V := V) hinvxPos hxy
  have h₂ :
      realLE (realMul (realMul (realInv x) x) (realInv y))
        (realMul (realMul (realInv x) y) (realInv y)) :=
    realLE_mul_right_of_pos (V := V) h₁ hinvyPos
  have hleft :
      realMul (realMul (realInv x) x) (realInv y) = realInv y := by
    rw [realMul_inv_left (V := V) hx hxNe, realMul_one_left (V := V) hinvy]
  have hright :
      realMul (realMul (realInv x) y) (realInv y) = realInv x := by
    calc
      realMul (realMul (realInv x) y) (realInv y)
          = realMul (realInv x) (realMul y (realInv y)) := by
              rw [realMul_assoc (V := V) hinvx hy hinvy]
      _ = realMul (realInv x) realOne := by
            rw [realMul_inv_right (V := V) hy hyNe]
      _ = realInv x := by
            rw [realMul_one_right (V := V) hinvx]
  simpa [hleft, hright] using h₂

/-- A positive coordinate weight for the countable product.  We cap the
reciprocal at `1` so each scaled bounded coordinate metric stays bounded by
`1` without a separate estimate. -/
noncomputable def metricSequenceWeight (n : V) : V :=
  realMin (realInv (realOfNat (succ n))) (realOne : V)

instance metricSequenceWeight.definable :
    ℒₛₑₜ-function₁[V] metricSequenceWeight := by
  change ℒₛₑₜ-function₁[V] (fun n ↦
    realMin (realInv (realOfNat (succ n))) (realOne : V))
  definability --slow

lemma realOfNat_succ_pos {n : V} (hn : n ∈ (ω : V)) :
    realLT realZero (realOfNat (succ n)) := by
  have hsuccω : succ n ∈ (ω : V) := ω_succ_closed hn
  have hsucc_ne_zero : succ n ≠ (0 : V) := by
    intro hzero
    have hn_empty : n ∈ (0 : V) := by
      simpa [hzero] using mem_succ_self n
    exact not_mem_empty hn_empty
  simpa [realOfNat] using
    realOfRational_pos_of_rationalPos (V := V)
      (rationalOfNat_pos_of_mem_ω_ne_zero (V := V) hsuccω hsucc_ne_zero)

lemma realOfNat_le_of_subset {m n : V}
    (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) (hmn : m ⊆ n) :
    realLE (realOfNat m) (realOfNat n) := by
  have hmRat : rationalOfNat m ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) hmω
  have hnRat : rationalOfNat n ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) hnω
  simpa [realOfNat] using
    (realOfRational_le_iff (V := V) hmRat hnRat).2
      ((rationalOfNat_le_iff (V := V) hmω hnω).2 hmn)

lemma metricSequenceWeight_pos {n : V} (hn : n ∈ (ω : V)) :
    realLT realZero (metricSequenceWeight n) := by
  exact realMin_pos (V := V)
    (realInv_pos (V := V) (realOfNat_succ_pos (V := V) hn))
    (realZero_lt_realOne (V := V))

lemma metricSequenceWeight_mem_reals {n : V} (hn : n ∈ (ω : V)) :
    metricSequenceWeight n ∈ (reals : V) :=
  (metricSequenceWeight_pos (V := V) hn).2.1

lemma metricSequenceWeight_le_one {n : V} (hn : n ∈ (ω : V)) :
    realLE (metricSequenceWeight n) (realOne : V) := by
  have hpos : realLT realZero (realOfNat (succ n)) :=
    realOfNat_succ_pos (V := V) hn
  have hne : realOfNat (succ n) ≠ realZero := by
    intro hEq
    exact ((ssubset_def (x := realZero) (y := realOfNat (succ n))).1
      hpos.2.2).2 hEq.symm
  exact realMin_le_right (V := V)
    (realInv_mem_reals (V := V) hpos.2.1 hne)
    (realOne_mem_reals (V := V))

lemma metricSequenceWeight_le_inv_succ {n : V} (hn : n ∈ (ω : V)) :
    realLE (metricSequenceWeight n) (realInv (realOfNat (succ n))) := by
  have hpos : realLT realZero (realOfNat (succ n)) :=
    realOfNat_succ_pos (V := V) hn
  have hne : realOfNat (succ n) ≠ realZero := by
    intro hEq
    exact ((ssubset_def (x := realZero) (y := realOfNat (succ n))).1
      hpos.2.2).2 hEq.symm
  exact realMin_le_left (V := V)
    (realInv_mem_reals (V := V) hpos.2.1 hne)
    (realOne_mem_reals (V := V))

omit [V ⊧ₘ* 𝗭𝗙] in
lemma nat_subset_succ_of_not_mem {N i : V}
    (hNω : N ∈ (ω : V)) (hiω : i ∈ (ω : V)) (hiN : i ∉ N) :
    N ⊆ succ i := by
  letI : IsOrdinal N := IsOrdinal.of_mem hNω
  letI : IsOrdinal i := IsOrdinal.of_mem hiω
  rcases IsOrdinal.subset_or_supset (α := N) (β := i) with hNi | hiNsub
  · intro z hz
    exact mem_succ_iff.mpr (Or.inr (hNi z hz))
  · rcases (IsOrdinal.subset_iff (α := i) (β := N)).1 hiNsub with hEq | hiMem
    · intro z hz
      have hzi : z ∈ i := by simpa [hEq] using hz
      exact mem_succ_iff.mpr (Or.inr hzi)
    · exact False.elim (hiN hiMem)

lemma metricSequenceWeight_lt_of_not_mem_prefix {N i δ : V}
    (hNω : N ∈ (ω : V)) (hN0 : N ≠ (0 : V))
    (hNinv : realLT (realInv (realOfNat N)) δ)
    (hiω : i ∈ (ω : V)) (hiN : i ∉ N) :
    realLT (metricSequenceWeight i) δ := by
  have hsuccω : succ i ∈ (ω : V) := ω_succ_closed hiω
  have hNsucc : N ⊆ succ i :=
    nat_subset_succ_of_not_mem (V := V) hNω hiω hiN
  have hNPos : realLT realZero (realOfNat N) := by
    simpa [realOfNat] using
      realOfRational_pos_of_rationalPos (V := V)
        (rationalOfNat_pos_of_mem_ω_ne_zero (V := V) hNω hN0)
  have hsuccPos : realLT realZero (realOfNat (succ i)) :=
    realOfNat_succ_pos (V := V) hiω
  have hNleSucc :
      realLE (realOfNat N) (realOfNat (succ i)) :=
    realOfNat_le_of_subset (V := V) hNω hsuccω hNsucc
  have hinvLe :
      realLE (realInv (realOfNat (succ i))) (realInv (realOfNat N)) :=
    realInv_le_realInv_of_realLE_pos (V := V) hNPos hsuccPos hNleSucc
  have hweightLe :
      realLE (metricSequenceWeight i) (realInv (realOfNat (succ i))) :=
    metricSequenceWeight_le_inv_succ (V := V) hiω
  exact realLT_of_realLE_of_realLT (V := V)
    (realLE_trans (V := V) hweightLe hinvLe) hNinv

/-- The nth coordinate metric space used by the weighted product: first bound
the original metric, then scale it by the nth product weight. -/
noncomputable def weightedMetricSpaceAt (M n : V) : V :=
  Metric.mk (Metric.space (M ‘ n))
    (scaledMetric (metricSequenceWeight n)
      (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
      (Metric.space (M ‘ n)))

instance weightedMetricSpaceAt.definable :
    ℒₛₑₜ-function₂[V] weightedMetricSpaceAt := by
  change ℒₛₑₜ-function₂[V] (fun M n ↦
    Metric.mk (Metric.space (M ‘ n))
      (scaledMetric (metricSequenceWeight n)
        (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
        (Metric.space (M ‘ n))))
  definability --slow

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.space_weightedMetricSpaceAt (M n : V) :
    Metric.space (weightedMetricSpaceAt M n) = Metric.space (M ‘ n) := by
  simp [weightedMetricSpaceAt]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.distance_weightedMetricSpaceAt (M n : V) :
    Metric.distance (weightedMetricSpaceAt M n) =
      scaledMetric (metricSequenceWeight n)
        (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
        (Metric.space (M ‘ n)) := by
  simp [weightedMetricSpaceAt]

lemma weightedMetricSpaceAt_isMetricSpace {M n : V}
    (hM : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    IsMetricSpace (weightedMetricSpaceAt M n) := by
  have hMetric : IsMetricOn (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)) :=
    hM.value_isMetricOn hn
  have hb : IsMetricOn
      (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
      (Metric.space (M ‘ n)) :=
    boundedMetric_isMetricOn (V := V) hMetric
  simpa [IsMetricSpace, weightedMetricSpaceAt] using
    scaledMetric_isMetricOn (V := V) hb (metricSequenceWeight_pos (V := V) hn)

noncomputable def weightedMetricSpaceSequence (M : V) : V := by
  classical
  let F : V → V := fun n ↦ weightedMetricSpaceAt M n
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun n ↦ weightedMetricSpaceAt M n)
    definability
  exact Classical.choose <|
    replacement_graph_exists_on_of_definableFunction
      (X := (ω : V)) (F := F) hFdef

lemma weightedMetricSpaceSequence_spec (M : V) :
    IsFunction (weightedMetricSpaceSequence M) ∧
      domain (weightedMetricSpaceSequence M) = (ω : V) ∧
      ∀ n ∈ (ω : V), ∀ y,
        ⟨n, y⟩ₖ ∈ weightedMetricSpaceSequence M ↔
          y = weightedMetricSpaceAt M n := by
  classical
  let F : V → V := fun n ↦ weightedMetricSpaceAt M n
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun n ↦ weightedMetricSpaceAt M n)
    definability
  simpa [weightedMetricSpaceSequence, F] using
    (Classical.choose_spec <|
      replacement_graph_exists_on_of_definableFunction
        (X := (ω : V)) (F := F) hFdef)

lemma weightedMetricSpaceSequence_value (M n : V) (hn : n ∈ (ω : V)) :
    (weightedMetricSpaceSequence M) ‘ n = weightedMetricSpaceAt M n := by
  have hspec := weightedMetricSpaceSequence_spec (V := V) M
  letI : IsFunction (weightedMetricSpaceSequence M) := hspec.1
  have hdom : n ∈ domain (weightedMetricSpaceSequence M) := by
    simpa [hspec.2.1] using hn
  exact (IsFunction.value_eq_iff_kpair_mem
    (f := weightedMetricSpaceSequence M) (x := n)
    (y := weightedMetricSpaceAt M n) hdom).2
      ((hspec.2.2 n hn (weightedMetricSpaceAt M n)).2 rfl)

lemma weightedMetricSpaceSequence_space_value (M n : V) (hn : n ∈ (ω : V)) :
    Metric.space ((weightedMetricSpaceSequence M) ‘ n) = Metric.space (M ‘ n) := by
  rw [weightedMetricSpaceSequence_value (V := V) M n hn]
  simp

lemma weightedMetricSpaceSequence_distance_value (M n : V) (hn : n ∈ (ω : V)) :
    Metric.distance ((weightedMetricSpaceSequence M) ‘ n) =
      scaledMetric (metricSequenceWeight n)
        (boundedMetric (Metric.distance (M ‘ n)) (Metric.space (M ‘ n)))
        (Metric.space (M ‘ n)) := by
  rw [weightedMetricSpaceSequence_value (V := V) M n hn]
  simp

lemma weightedMetricSpaceSequence_isMetricSpaceSequence {M : V}
    (hM : IsMetricSpaceSequence M) :
    IsMetricSpaceSequence (weightedMetricSpaceSequence M) := by
  have hspec := weightedMetricSpaceSequence_spec (V := V) M
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  intro n hn
  have hval : (weightedMetricSpaceSequence M) ‘ n = weightedMetricSpaceAt M n :=
    weightedMetricSpaceSequence_value (V := V) M n hn
  constructor
  · rw [hval]
    simp [weightedMetricSpaceAt]
  · rw [hval]
    exact weightedMetricSpaceAt_isMetricSpace (V := V) hM hn

lemma weightedMetricSequenceProductCoordinateDistance_le_weight {M f g n : V}
    (hM : IsMetricSpaceSequence M)
    (hf : f ∈ metricSequenceProductCarrier (weightedMetricSpaceSequence M))
    (hg : g ∈ metricSequenceProductCarrier (weightedMetricSpaceSequence M))
    (hn : n ∈ (ω : V)) :
    realLE
      (metricSequenceProductCoordinateDistance (weightedMetricSpaceSequence M) f g n)
      (metricSequenceWeight n) := by
  let W : V := weightedMetricSpaceSequence M
  let X : V := Metric.space (M ‘ n)
  let d : V := Metric.distance (M ‘ n)
  let ρ : V := boundedMetric d X
  have hW : IsMetricSpaceSequence W :=
    weightedMetricSpaceSequence_isMetricSpaceSequence (V := V) hM
  have hMetric : IsMetricOn d X := by
    dsimp [d, X]
    exact hM.value_isMetricOn hn
  have hρ : IsMetricOn ρ X := by
    dsimp [ρ]
    exact boundedMetric_isMetricOn (V := V) hMetric
  have hfnW : f ‘ n ∈ Metric.space (W ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hf hn
  have hgnW : g ‘ n ∈ Metric.space (W ‘ n) :=
    MetricSequenceProductCarrier.value_mem_space hg hn
  have hfn : f ‘ n ∈ X := by
    dsimp [W, X] at hfnW ⊢
    simpa [weightedMetricSpaceSequence_space_value (V := V) M n hn] using hfnW
  have hgn : g ‘ n ∈ X := by
    dsimp [W, X] at hgnW ⊢
    simpa [weightedMetricSpaceSequence_space_value (V := V) M n hn] using hgnW
  have hdistReal :
      (Metric.distance (W ‘ n)) ‘ ⟨f ‘ n, g ‘ n⟩ₖ ∈ (reals : V) :=
    (hW.value_isMetricOn hn).value_mem_reals hfnW hgnW
  have hcoordLeDist :
      realLE
        (metricSequenceProductCoordinateDistance W f g n)
        ((Metric.distance (W ‘ n)) ‘ ⟨f ‘ n, g ‘ n⟩ₖ) := by
    dsimp [metricSequenceProductCoordinateDistance]
    exact realMin_le_left (V := V) hdistReal (realOne_mem_reals (V := V))
  have hρleOne : realLE (ρ ‘ ⟨f ‘ n, g ‘ n⟩ₖ) (realOne : V) := by
    dsimp [ρ, d, X]
    rw [boundedMetric_value (V := V) hMetric hfn hgn]
    exact realMin_le_right (V := V) (hMetric.value_mem_reals hfn hgn)
      (realOne_mem_reals (V := V))
  have hscaleLe :
      realLE (realMul (metricSequenceWeight n) (ρ ‘ ⟨f ‘ n, g ‘ n⟩ₖ))
        (realMul (metricSequenceWeight n) (realOne : V)) :=
    realLE_mul_left_of_pos (V := V) (metricSequenceWeight_pos (V := V) hn) hρleOne
  have hdistLeWeight :
      realLE ((Metric.distance (W ‘ n)) ‘ ⟨f ‘ n, g ‘ n⟩ₖ)
        (metricSequenceWeight n) := by
    dsimp [W, ρ, d, X]
    rw [weightedMetricSpaceSequence_distance_value (V := V) M n hn]
    rw [scaledMetric_value (V := V) hρ
      (metricSequenceWeight_mem_reals (V := V) hn) hfn hgn]
    simpa [realMul_one_right (V := V) (metricSequenceWeight_mem_reals (V := V) hn)]
      using hscaleLe
  exact realLE_trans (V := V) hcoordLeDist hdistLeWeight

lemma weightedMetricSpaceAt_topologicalSpace_eq {M n : V}
    (hM : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    Metric.topologicalSpace (weightedMetricSpaceAt M n) =
      Metric.topologicalSpace (M ‘ n) := by
  let X : V := Metric.space (M ‘ n)
  let d : V := Metric.distance (M ‘ n)
  let ρ : V := boundedMetric d X
  let σ : V := scaledMetric (metricSequenceWeight n) ρ X
  have hMetric : IsMetricOn d X := by
    dsimp [d, X]
    exact hM.value_isMetricOn hn
  have hρ : IsMetricOn ρ X := by
    dsimp [ρ]
    exact boundedMetric_isMetricOn (V := V) hMetric
  have hσeq : metricTopologicalSpace σ X = metricTopologicalSpace ρ X := by
    dsimp [σ]
    exact scaledMetric_metricTopologicalSpace_eq (V := V) hρ
      (metricSequenceWeight_pos (V := V) hn)
  have hρeq : metricTopologicalSpace ρ X = metricTopologicalSpace d X := by
    dsimp [ρ]
    exact boundedMetric_metricTopologicalSpace_eq (V := V) hMetric
  calc
    Metric.topologicalSpace (weightedMetricSpaceAt M n)
        = metricTopologicalSpace σ X := by
            simp [Metric.topologicalSpace, weightedMetricSpaceAt, σ, ρ, d, X]
    _ = metricTopologicalSpace ρ X := hσeq
    _ = metricTopologicalSpace d X := hρeq
    _ = Metric.topologicalSpace (M ‘ n) := by
            simp [Metric.topologicalSpace, d, X]

lemma weightedMetricSpaceSequence_topologicalSpace_value_eq {M n : V}
    (hM : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    Metric.topologicalSpace ((weightedMetricSpaceSequence M) ‘ n) =
      Metric.topologicalSpace (M ‘ n) := by
  rw [weightedMetricSpaceSequence_value (V := V) M n hn]
  exact weightedMetricSpaceAt_topologicalSpace_eq (V := V) hM hn

/-- The weighted countable product metric, implemented by feeding the weighted
coordinate sequence into the already-proved unweighted product construction. -/
noncomputable def weightedMetricSequenceProduct (M : V) : V :=
  metricSequenceProduct (weightedMetricSpaceSequence M)

@[simp] lemma Metric.space_weightedMetricSequenceProduct (M : V) :
    Metric.space (weightedMetricSequenceProduct M) =
      metricSequenceProductCarrier (weightedMetricSpaceSequence M) := by
  simp [weightedMetricSequenceProduct]

@[simp] lemma Metric.distance_weightedMetricSequenceProduct (M : V) :
    Metric.distance (weightedMetricSequenceProduct M) =
      metricSequenceProductDistance (weightedMetricSpaceSequence M) := by
  simp [weightedMetricSequenceProduct]

lemma weightedMetricSequenceProduct_isMetricSpace {M : V}
    (hM : IsMetricSpaceSequence M) :
    IsMetricSpace (weightedMetricSequenceProduct M) := by
  simpa [weightedMetricSequenceProduct] using
    metricSequenceProduct_isMetricSpace (V := V)
      (weightedMetricSpaceSequence_isMetricSpaceSequence (V := V) hM)

/-- A finite-coordinate product neighborhood: coordinates in `N` lie in the
corresponding coordinate metric ball around `x`, and the other coordinates are
unrestricted. -/
noncomputable def metricSequenceFiniteCoordinateBall (M x ε N : V) : V :=
  {y ∈ metricSequenceProductCarrier M ;
    ∀ i : V, i ∈ N →
      y ‘ i ∈ metricBall (Metric.distance (M ‘ i)) (Metric.space (M ‘ i)) (x ‘ i) ε}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_metricSequenceFiniteCoordinateBall_iff {M x ε N y : V} :
    y ∈ metricSequenceFiniteCoordinateBall M x ε N ↔
      y ∈ metricSequenceProductCarrier M ∧
        ∀ i : V, i ∈ N →
          y ‘ i ∈ metricBall (Metric.distance (M ‘ i)) (Metric.space (M ‘ i)) (x ‘ i) ε := by
  change y ∈ {y ∈ metricSequenceProductCarrier M ;
    ∀ i : V, i ∈ N →
      y ‘ i ∈ metricBall (Metric.distance (M ‘ i)) (Metric.space (M ‘ i)) (x ‘ i) ε} ↔ _
  simp only [mem_sep_iff]

lemma metricSequenceFiniteCoordinateBall_mem_productTopology {M x ε N : V}
    (hM : IsMetricSpaceSequence M) (hx : x ∈ metricSequenceProductCarrier M)
    (hε : realLT realZero ε) (hN : N ∈ (ω : V)) :
    metricSequenceFiniteCoordinateBall M x ε N ∈
      productTopology (metricTopologicalSpaceSequence M) (ω : V) := by
  let F : V := metricTopologicalSpaceSequence M
  let X : V := productSpace F (ω : V)
  have hF : IsTopologicalFamilyOn F (ω : V) :=
    metricTopologicalSpaceSequence_isTopologicalFamilyOn (V := V) hM
  have hXeq : metricSequenceProductCarrier M = X := by
    dsimp [X, F]
    exact metricSequenceProductCarrier_eq_productSpace_metricTopologicalSpaceSequence
      (V := V) hM
  have hτ : IsTopologyOn (productTopology F (ω : V)) X := by
    dsimp [X, F]
    exact productTopology_isTopology (V := V) hF (inferInstance : IsNonempty (ω : V))
  let P : V → Prop := fun k ↦
    ∃ Z : V, Z ∈ productTopology F (ω : V) ∧
      ∀ y : V, y ∈ Z ↔
        y ∈ metricSequenceProductCarrier M ∧
          ∀ i : V, i ∈ k →
            y ‘ i ∈ metricBall (Metric.distance (M ‘ i)) (Metric.space (M ‘ i)) (x ‘ i) ε
  have hP : ℒₛₑₜ-predicate[V] P := by
    dsimp [P]
    definability
  have hAll : ∀ k : V, k ∈ (ω : V) → P k := by
    refine naturalNumber_induction (V := V) (P := P) hP ?_ ?_
    · dsimp [P]
      refine ⟨X, hτ.space_mem, ?_⟩
      intro y
      constructor
      · intro hyX
        refine ⟨by simpa [hXeq] using hyX, ?_⟩
        intro i hi
        exact False.elim (not_mem_empty hi)
      · intro hy
        simpa [hXeq] using hy.1
    · intro k hkω ih
      rcases ih with ⟨Z, hZopen, hZspec⟩
      let U : V :=
        metricBall (Metric.distance (M ‘ k)) (Metric.space (M ‘ k)) (x ‘ k) ε
      let C : V := productCylinder F (ω : V) k U
      have hxk : x ‘ k ∈ Metric.space (M ‘ k) :=
        MetricSequenceProductCarrier.value_mem_space hx hkω
      have hUopen : U ∈ Topology.topology (F ‘ k) := by
        have hBallOpen :
            U ∈ metricTopology (Metric.distance (M ‘ k)) (Metric.space (M ‘ k)) := by
          dsimp [U]
          exact (hM.value_isMetricOn hkω).metricBasis_isBasis.mem_basisTopology
            (metricBall_mem_basis (d := Metric.distance (M ‘ k))
              (X := Metric.space (M ‘ k)) hxk hε)
        dsimp [F]
        rw [metricTopologicalSpaceSequence_topology_value (V := V) M k hkω]
        exact hBallOpen
      have hCsub : C ∈ productSubbasis F (ω : V) :=
        hF.productCylinder_mem_subbasis hkω hUopen
      have hCopen : C ∈ productTopology F (ω : V) := by
        dsimp [productTopology]
        exact (hF.productSubbasis_isSubbasis
          (inferInstance : IsNonempty (ω : V))).mem_subbasisTopology hCsub
      dsimp [P]
      refine ⟨Z ∩ C, hτ.inter_mem hZopen hCopen, ?_⟩
      intro y
      constructor
      · intro hy
        rcases mem_inter_iff.mp hy with ⟨hyZ, hyC⟩
        rcases (hZspec y).mp hyZ with ⟨hyCarrier, hyCoord⟩
        have hyk : y ‘ k ∈ U :=
          (mem_productCylinder_iff (F := F) (I := (ω : V))
            (i := k) (U := U) (f := y)).mp hyC |>.2
        refine ⟨hyCarrier, ?_⟩
        intro i hiSucc
        rcases mem_succ_iff.mp hiSucc with hEqik | hik
        · simpa [U, hEqik] using hyk
        · exact hyCoord i hik
      · intro hy
        rcases hy with ⟨hyCarrier, hyCoord⟩
        refine mem_inter_iff.mpr ⟨?_, ?_⟩
        · exact (hZspec y).mpr ⟨hyCarrier, fun i hik ↦
            hyCoord i (mem_succ_iff.mpr (Or.inr hik))⟩
        · refine (mem_productCylinder_iff (F := F) (I := (ω : V))
            (i := k) (U := U) (f := y)).2 ?_
          have hyProd : y ∈ productSpace F (ω : V) := by
            have hyX : y ∈ X := by simpa [hXeq] using hyCarrier
            simpa [X] using hyX
          refine ⟨hyProd, ?_⟩
          simpa [U] using hyCoord k (mem_succ_self k)
  rcases hAll N hN with ⟨Z, hZopen, hZspec⟩
  have hEq : metricSequenceFiniteCoordinateBall M x ε N = Z := by
    ext y
    exact (mem_metricSequenceFiniteCoordinateBall_iff
      (M := M) (x := x) (ε := ε) (N := N) (y := y)).trans (hZspec y).symm
  simpa [hEq] using hZopen

omit [V ⊧ₘ* 𝗭𝗙] in
lemma metricSequenceFiniteCoordinateBall_self {M x ε N : V}
    (hM : IsMetricSpaceSequence M) (hx : x ∈ metricSequenceProductCarrier M)
    (hε : realLT realZero ε) (hN : N ∈ (ω : V)) :
    x ∈ metricSequenceFiniteCoordinateBall M x ε N := by
  refine (mem_metricSequenceFiniteCoordinateBall_iff
    (M := M) (x := x) (ε := ε) (N := N) (y := x)).2 ?_
  refine ⟨hx, ?_⟩
  intro i hiN
  have hiω : i ∈ (ω : V) := IsOrdinal.ω.transitive _ hN _ hiN
  have hxi : x ‘ i ∈ Metric.space (M ‘ i) :=
    MetricSequenceProductCarrier.value_mem_space hx hiω
  have hzero :
      (Metric.distance (M ‘ i)) ‘ ⟨x ‘ i, x ‘ i⟩ₖ = realZero :=
    (hM.value_isMetricOn hiω).zero (x ‘ i) hxi
  exact (mem_metricBall_iff (d := Metric.distance (M ‘ i))
    (X := Metric.space (M ‘ i)) (x := x ‘ i) (ε := ε) (y := x ‘ i)).2
      ⟨hxi, by simpa [hzero] using hε⟩

lemma metricSequenceFiniteCoordinateBall_subset_weightedProductBall {M x δ η N : V}
    (hM : IsMetricSpaceSequence M)
    (hx : x ∈ metricSequenceProductCarrier (weightedMetricSpaceSequence M))
    (hδ : realLT realZero δ) (hδη : realLT δ η)
    (hTail : ∀ i : V, i ∈ (ω : V) → i ∉ N → realLT (metricSequenceWeight i) δ) :
    metricSequenceFiniteCoordinateBall (weightedMetricSpaceSequence M) x δ N ⊆
      metricBall (metricSequenceProductDistance (weightedMetricSpaceSequence M))
        (metricSequenceProductCarrier (weightedMetricSpaceSequence M)) x η := by
  let W : V := weightedMetricSpaceSequence M
  have hW : IsMetricSpaceSequence W :=
    weightedMetricSpaceSequence_isMetricSpaceSequence (V := V) hM
  intro y hy
  rcases (mem_metricSequenceFiniteCoordinateBall_iff
    (M := W) (x := x) (ε := δ) (N := N) (y := y)).mp hy with
    ⟨hyCarrier, hyCoord⟩
  have hUpper : IsUpperBound (metricSequenceProductDistanceSet W x y) δ := by
    refine ⟨hδ.2.1, ?_⟩
    intro r hr
    rcases (mem_metricSequenceProductDistanceSet_iff
      (M := W) (f := x) (g := y) (r := r)).mp hr with
      ⟨_hrReal, i, hiω, rfl⟩
    by_cases hiN : i ∈ N
    · have hyiBall : y ‘ i ∈
          metricBall (Metric.distance (W ‘ i)) (Metric.space (W ‘ i)) (x ‘ i) δ :=
        hyCoord i hiN
      rcases (mem_metricBall_iff (d := Metric.distance (W ‘ i))
        (X := Metric.space (W ‘ i)) (x := x ‘ i) (ε := δ)
        (y := y ‘ i)).mp hyiBall with
        ⟨_hyiSpace, hdistLt⟩
      have hxiW : x ‘ i ∈ Metric.space (W ‘ i) :=
        MetricSequenceProductCarrier.value_mem_space hx hiω
      have hyiW : y ‘ i ∈ Metric.space (W ‘ i) :=
        MetricSequenceProductCarrier.value_mem_space hyCarrier hiω
      have hdistReal :
          (Metric.distance (W ‘ i)) ‘ ⟨x ‘ i, y ‘ i⟩ₖ ∈ (reals : V) :=
        (hW.value_isMetricOn hiω).value_mem_reals hxiW hyiW
      have hcoordLe :
          realLE (metricSequenceProductCoordinateDistance W x y i)
            ((Metric.distance (W ‘ i)) ‘ ⟨x ‘ i, y ‘ i⟩ₖ) := by
        dsimp [metricSequenceProductCoordinateDistance]
        exact realMin_le_left (V := V) hdistReal (realOne_mem_reals (V := V))
      exact realLE_of_realLT (V := V)
        (realLT_of_realLE_of_realLT (V := V) hcoordLe hdistLt)
    · have hcoordLeWeight :
          realLE (metricSequenceProductCoordinateDistance W x y i)
            (metricSequenceWeight i) := by
        dsimp [W]
        exact weightedMetricSequenceProductCoordinateDistance_le_weight
          (V := V) hM hx hyCarrier hiω
      exact realLE_of_realLT (V := V)
        (realLT_of_realLE_of_realLT (V := V) hcoordLeWeight (hTail i hiω hiN))
  have hsupLe :
      realLE (⋃ˢ metricSequenceProductDistanceSet W x y) δ :=
    sUnion_realLE_of_isUpperBound (V := V)
      (metricSequenceProductDistanceSet_nonempty (V := V) hW hx hyCarrier) hUpper
  have hdistLt :
      realLT ((metricSequenceProductDistance W) ‘ ⟨x, y⟩ₖ) η := by
    rw [metricSequenceProductDistance_value (V := V) hW hx hyCarrier]
    exact realLT_of_realLE_of_realLT (V := V) hsupLe hδη
  exact (mem_metricBall_iff (d := metricSequenceProductDistance W)
    (X := metricSequenceProductCarrier W) (x := x) (ε := η) (y := y)).2
      ⟨hyCarrier, hdistLt⟩

lemma metricSequenceSpaceUnion_weightedMetricSpaceSequence_eq {M : V}
    (hM : IsMetricSpaceSequence M) :
    metricSequenceSpaceUnion (weightedMetricSpaceSequence M) =
      metricSequenceSpaceUnion M := by
  have hW : IsMetricSpaceSequence (weightedMetricSpaceSequence M) :=
    weightedMetricSpaceSequence_isMetricSpaceSequence (V := V) hM
  ext x
  constructor
  · intro hx
    rcases (mem_metricSequenceSpaceUnion_iff
      (M := weightedMetricSpaceSequence M) (x := x)).mp hx with
      ⟨_hxBig, n, hn, hxW⟩
    have hxM : x ∈ Metric.space (M ‘ n) := by
      simpa [weightedMetricSpaceSequence_space_value (V := V) M n hn] using hxW
    exact hM.mem_metricSequenceSpaceUnion hn hxM
  · intro hx
    rcases (mem_metricSequenceSpaceUnion_iff (M := M) (x := x)).mp hx with
      ⟨_hxBig, n, hn, hxM⟩
    have hxW : x ∈ Metric.space ((weightedMetricSpaceSequence M) ‘ n) := by
      simpa [weightedMetricSpaceSequence_space_value (V := V) M n hn] using hxM
    exact hW.mem_metricSequenceSpaceUnion hn hxW

lemma metricSequenceProductCarrier_weightedMetricSpaceSequence_eq {M : V}
    (hM : IsMetricSpaceSequence M) :
    metricSequenceProductCarrier (weightedMetricSpaceSequence M) =
      metricSequenceProductCarrier M := by
  have hUnion :
      metricSequenceSpaceUnion (weightedMetricSpaceSequence M) =
        metricSequenceSpaceUnion M :=
    metricSequenceSpaceUnion_weightedMetricSpaceSequence_eq (V := V) hM
  ext f
  constructor
  · intro hf
    rcases (mem_metricSequenceProductCarrier_iff
      (M := weightedMetricSpaceSequence M) (f := f)).mp hf with
      ⟨hfFun, hfCoord⟩
    refine (mem_metricSequenceProductCarrier_iff (M := M) (f := f)).2 ?_
    refine ⟨by simpa [hUnion] using hfFun, ?_⟩
    intro n hn
    simpa [weightedMetricSpaceSequence_space_value (V := V) M n hn] using
      hfCoord n hn
  · intro hf
    rcases (mem_metricSequenceProductCarrier_iff (M := M) (f := f)).mp hf with
      ⟨hfFun, hfCoord⟩
    refine (mem_metricSequenceProductCarrier_iff
      (M := weightedMetricSpaceSequence M) (f := f)).2 ?_
    refine ⟨by simpa [hUnion] using hfFun, ?_⟩
    intro n hn
    simpa [weightedMetricSpaceSequence_space_value (V := V) M n hn] using
      hfCoord n hn

lemma metricTopologicalSpaceSequence_weightedMetricSpaceSequence_value_eq {M n : V}
    (hM : IsMetricSpaceSequence M) (hn : n ∈ (ω : V)) :
    (metricTopologicalSpaceSequence (weightedMetricSpaceSequence M)) ‘ n =
      (metricTopologicalSpaceSequence M) ‘ n := by
  rw [metricTopologicalSpaceSequence_value (V := V)
    (weightedMetricSpaceSequence M) n hn]
  rw [metricTopologicalSpaceSequence_value (V := V) M n hn]
  exact weightedMetricSpaceSequence_topologicalSpace_value_eq (V := V) hM hn

lemma productSpace_metricTopologicalSpaceSequence_weightedMetricSpaceSequence_eq {M : V}
    (hM : IsMetricSpaceSequence M) :
    productSpace (metricTopologicalSpaceSequence (weightedMetricSpaceSequence M))
        (ω : V) =
      productSpace (metricTopologicalSpaceSequence M) (ω : V) := by
  have hW : IsMetricSpaceSequence (weightedMetricSpaceSequence M) :=
    weightedMetricSpaceSequence_isMetricSpaceSequence (V := V) hM
  calc
    productSpace (metricTopologicalSpaceSequence (weightedMetricSpaceSequence M))
        (ω : V)
        = metricSequenceProductCarrier (weightedMetricSpaceSequence M) := by
            exact (metricSequenceProductCarrier_eq_productSpace_metricTopologicalSpaceSequence
              (V := V) hW).symm
    _ = metricSequenceProductCarrier M :=
            metricSequenceProductCarrier_weightedMetricSpaceSequence_eq (V := V) hM
    _ = productSpace (metricTopologicalSpaceSequence M) (ω : V) :=
            metricSequenceProductCarrier_eq_productSpace_metricTopologicalSpaceSequence
              (V := V) hM

lemma productSubbasis_metricTopologicalSpaceSequence_weightedMetricSpaceSequence_eq {M : V}
    (hM : IsMetricSpaceSequence M) :
    productSubbasis (metricTopologicalSpaceSequence (weightedMetricSpaceSequence M))
        (ω : V) =
      productSubbasis (metricTopologicalSpaceSequence M) (ω : V) := by
  let W : V := weightedMetricSpaceSequence M
  let FW : V := metricTopologicalSpaceSequence W
  let F : V := metricTopologicalSpaceSequence M
  have hFW : IsTopologicalFamilyOn FW (ω : V) :=
    metricTopologicalSpaceSequence_isTopologicalFamilyOn
      (weightedMetricSpaceSequence_isMetricSpaceSequence hM)
  have hF : IsTopologicalFamilyOn F (ω : V) :=
    metricTopologicalSpaceSequence_isTopologicalFamilyOn hM
  have hProd : productSpace FW (ω : V) = productSpace F (ω : V) := by
    dsimp [FW, F, W]
    exact productSpace_metricTopologicalSpaceSequence_weightedMetricSpaceSequence_eq
      (V := V) hM
  ext S
  constructor
  · intro hS
    rcases (mem_productSubbasis_iff (F := FW) (I := (ω : V)) (W := S) hFW).mp hS with
      ⟨hSsub, i, hi, U, hU, hSeq⟩
    have hFi : FW ‘ i = F ‘ i := by
      dsimp [FW, F, W]
      exact metricTopologicalSpaceSequence_weightedMetricSpaceSequence_value_eq
        (V := V) hM hi
    have hU' : U ∈ Topology.topology (F ‘ i) := by
      simpa [hFi] using hU
    have hCyl :
        productCylinder FW (ω : V) i U =
          productCylinder F (ω : V) i U := by
      ext f
      constructor
      · intro hf
        rcases (mem_productCylinder_iff (F := FW) (I := (ω : V))
          (i := i) (U := U) (f := f)).mp hf with ⟨hfProd, hfi⟩
        exact (mem_productCylinder_iff (F := F) (I := (ω : V))
          (i := i) (U := U) (f := f)).2
            ⟨by simpa [hProd] using hfProd, hfi⟩
      · intro hf
        rcases (mem_productCylinder_iff (F := F) (I := (ω : V))
          (i := i) (U := U) (f := f)).mp hf with ⟨hfProd, hfi⟩
        exact (mem_productCylinder_iff (F := FW) (I := (ω : V))
          (i := i) (U := U) (f := f)).2
            ⟨by simpa [hProd] using hfProd, hfi⟩
    refine (mem_productSubbasis_iff (F := F) (I := (ω : V)) (W := S) hF).2 ?_
    refine ⟨?_, i, hi, U, hU', by simpa [hCyl] using hSeq⟩
    intro f hf
    simpa [hProd] using hSsub f hf
  · intro hS
    rcases (mem_productSubbasis_iff (F := F) (I := (ω : V)) (W := S) hF).mp hS with
      ⟨hSsub, i, hi, U, hU, hSeq⟩
    have hFi : FW ‘ i = F ‘ i := by
      dsimp [FW, F, W]
      exact metricTopologicalSpaceSequence_weightedMetricSpaceSequence_value_eq
        (V := V) hM hi
    have hU' : U ∈ Topology.topology (FW ‘ i) := by
      simpa [hFi] using hU
    have hCyl :
        productCylinder F (ω : V) i U =
          productCylinder FW (ω : V) i U := by
      ext f
      constructor
      · intro hf
        rcases (mem_productCylinder_iff (F := F) (I := (ω : V))
          (i := i) (U := U) (f := f)).mp hf with ⟨hfProd, hfi⟩
        exact (mem_productCylinder_iff (F := FW) (I := (ω : V))
          (i := i) (U := U) (f := f)).2
            ⟨by simpa [hProd] using hfProd, hfi⟩
      · intro hf
        rcases (mem_productCylinder_iff (F := FW) (I := (ω : V))
          (i := i) (U := U) (f := f)).mp hf with ⟨hfProd, hfi⟩
        exact (mem_productCylinder_iff (F := F) (I := (ω : V))
          (i := i) (U := U) (f := f)).2
            ⟨by simpa [hProd] using hfProd, hfi⟩
    refine (mem_productSubbasis_iff (F := FW) (I := (ω : V)) (W := S) hFW).2 ?_
    refine ⟨?_, i, hi, U, hU', by simpa [hCyl] using hSeq⟩
    intro f hf
    simpa [hProd] using hSsub f hf

lemma productTopology_metricTopologicalSpaceSequence_weightedMetricSpaceSequence_eq {M : V}
    (hM : IsMetricSpaceSequence M) :
    productTopology (metricTopologicalSpaceSequence (weightedMetricSpaceSequence M))
        (ω : V) =
      productTopology (metricTopologicalSpaceSequence M) (ω : V) := by
  dsimp [productTopology]
  rw [productSubbasis_metricTopologicalSpaceSequence_weightedMetricSpaceSequence_eq
    (V := V) hM]
  rw [productSpace_metricTopologicalSpaceSequence_weightedMetricSpaceSequence_eq
    (V := V) hM]

lemma weightedMetricSequenceProduct_metricTopology_eq_productTopology_weighted {M : V}
    (hM : IsMetricSpaceSequence M) :
    metricTopology (metricSequenceProductDistance (weightedMetricSpaceSequence M))
        (metricSequenceProductCarrier (weightedMetricSpaceSequence M)) =
      productTopology (metricTopologicalSpaceSequence (weightedMetricSpaceSequence M))
        (ω : V) := by
  let W : V := weightedMetricSpaceSequence M
  let F : V := metricTopologicalSpaceSequence W
  let X : V := productSpace F (ω : V)
  let D : V := metricSequenceProductDistance W
  have hW : IsMetricSpaceSequence W := by
    dsimp [W]
    exact weightedMetricSpaceSequence_isMetricSpaceSequence (V := V) hM
  have hF : IsTopologicalFamilyOn F (ω : V) := by
    dsimp [F]
    exact metricTopologicalSpaceSequence_isTopologicalFamilyOn (V := V) hW
  have hXeq : metricSequenceProductCarrier W = X := by
    dsimp [X, F]
    exact metricSequenceProductCarrier_eq_productSpace_metricTopologicalSpaceSequence
      (V := V) hW
  have hD : IsMetricOn D X := by
    dsimp [D]
    simpa [hXeq] using metricSequenceProductDistance_isMetricOn (V := V) hW
  have hMetricTop : IsTopologyOn (metricTopology D X) X :=
    metricTopology_isTopology (V := V) hD
  have hProdTop : IsTopologyOn (productTopology F (ω : V)) X := by
    dsimp [X]
    exact productTopology_isTopology (V := V) hF (inferInstance : IsNonempty (ω : V))
  change metricTopology D (metricSequenceProductCarrier W) =
    productTopology F (ω : V)
  rw [hXeq]
  apply subset_antisymm
  · change basisTopology (metricBasis D X) X ⊆ productTopology F (ω : V)
    refine IsTopologyOn.basisTopology_subset
      (τ := productTopology F (ω : V)) (X := X) (B := metricBasis D X)
      hProdTop ?_
    intro U hU
    rcases (mem_metricBasis_iff (d := D) (X := X) (U := U)).mp hU with
      ⟨_hUsub, a, haX, ε, hε, rfl⟩
    have hBallInProductBasis :
        metricBall D X a ε ∈ basisTopology (productTopology F (ω : V)) X := by
      refine (mem_basisTopology_iff
        (B := productTopology F (ω : V)) (X := X)
        (U := metricBall D X a ε)).2 ?_
      refine ⟨metricBall_subset D X a ε, ?_⟩
      intro x hxBall
      rcases (mem_metricBall_iff (d := D) (X := X) (x := a) (ε := ε) (y := x)).mp
        hxBall with ⟨hxX, hax⟩
      let margin : V := realAdd ε (realNeg (D ‘ ⟨a, x⟩ₖ))
      have hdax : D ‘ ⟨a, x⟩ₖ ∈ (reals : V) :=
        hD.value_mem_reals haX hxX
      have hmarginPos : realLT realZero margin := by
        dsimp [margin]
        exact (realLT_iff_realZero_LT_add_neg (V := V) hdax hε.2.1).1 hax
      let δ : V := realMul margin (realHalf : V)
      have hδPos : realLT realZero δ := by
        dsimp [δ]
        exact realMul_pos (V := V) hmarginPos (realHalf_pos (V := V))
      have hδMargin : realLT δ margin := by
        dsimp [δ]
        exact realMul_half_lt_self (V := V) hmarginPos
      rcases exists_inv_nat_real_lt_of_pos (V := V) hδPos with
        ⟨N, hNω, hN0, hNinv⟩
      let Z : V := metricSequenceFiniteCoordinateBall W x δ N
      have hxCarrier : x ∈ metricSequenceProductCarrier W := by
        rw [hXeq]
        exact hxX
      have hZopen : Z ∈ productTopology F (ω : V) := by
        dsimp [Z, F]
        exact metricSequenceFiniteCoordinateBall_mem_productTopology
          (V := V) hW hxCarrier hδPos hNω
      have hxZ : x ∈ Z := by
        dsimp [Z]
        exact metricSequenceFiniteCoordinateBall_self
          (V := V) hW hxCarrier hδPos hNω
      refine ⟨Z, hZopen, hxZ, ?_⟩
      intro y hyZ
      have hTail :
          ∀ i : V, i ∈ (ω : V) → i ∉ N →
            realLT (metricSequenceWeight i) δ := by
        intro i hiω hiN
        exact metricSequenceWeight_lt_of_not_mem_prefix
          (V := V) hNω hN0 hNinv hiω hiN
      have hyBallCarrier :
          y ∈ metricBall D (metricSequenceProductCarrier W) x margin := by
        dsimp [D]
        exact metricSequenceFiniteCoordinateBall_subset_weightedProductBall
          (V := V) hM hxCarrier hδPos hδMargin hTail y (by
            simpa [Z] using hyZ)
      have hyBallX : y ∈ metricBall D X x margin := by
        simpa [hXeq] using hyBallCarrier
      have hmarginLe :
          realLE margin (realAdd ε (realNeg (D ‘ ⟨a, x⟩ₖ))) := by
        dsimp [margin]
        exact realLE_refl (V := V) hmarginPos.2.1
      exact hD.metricBall_subset_of_radius_le_sub
        haX hxX hax hmarginLe y hyBallX
    exact IsTopologyOn.basisTopology_subset
      (τ := productTopology F (ω : V)) (X := X)
      (B := productTopology F (ω : V)) hProdTop
      (fun Z hZ ↦ hZ) (metricBall D X a ε) hBallInProductBasis
  · change productTopology F (ω : V) ⊆ metricTopology D X
    dsimp [productTopology]
    refine IsTopologyOn.subbasisTopology_subset_of_subset
      (τ := metricTopology D X) (X := X) (S := productSubbasis F (ω : V))
      hMetricTop ?_
    intro C hC
    rcases (mem_productSubbasis_iff (F := F) (I := (ω : V)) (W := C) hF).mp hC with
      ⟨hCsub, i, hi, U, hUopen, rfl⟩
    refine (mem_basisTopology_iff (B := metricBasis D X) (X := X)
      (U := productCylinder F (ω : V) i U)).2 ?_
    refine ⟨hCsub, ?_⟩
    intro x hxC
    rcases (mem_productCylinder_iff (F := F) (I := (ω : V))
      (i := i) (U := U) (f := x)).mp hxC with ⟨hxX, hxiU⟩
    have hxCarrier : x ∈ metricSequenceProductCarrier W := by
      rw [hXeq]
      exact hxX
    have hUmetric :
        U ∈ metricTopology (Metric.distance (W ‘ i)) (Metric.space (W ‘ i)) := by
      simpa [F, metricTopologicalSpaceSequence_topology_value (V := V) W i hi]
        using hUopen
    rcases (mem_basisTopology_iff
      (B := metricBasis (Metric.distance (W ‘ i)) (Metric.space (W ‘ i)))
      (X := Metric.space (W ‘ i))
      (U := U)).mp hUmetric with ⟨_hUsub, hUloc⟩
    rcases hUloc (x ‘ i) hxiU with ⟨B, hBbasis, hxiB, hBsub⟩
    rcases (mem_metricBasis_iff (d := Metric.distance (W ‘ i))
      (X := Metric.space (W ‘ i)) (U := B)).mp hBbasis with
      ⟨_hBsub, c, hc, ε, hε, rfl⟩
    rcases (mem_metricBall_iff (d := Metric.distance (W ‘ i))
      (X := Metric.space (W ‘ i)) (x := c) (ε := ε)
      (y := x ‘ i)).mp hxiB with ⟨hxiSpace, hcxi⟩
    let margin : V :=
      realAdd ε (realNeg ((Metric.distance (W ‘ i)) ‘ ⟨c, x ‘ i⟩ₖ))
    have hdcxi : (Metric.distance (W ‘ i)) ‘ ⟨c, x ‘ i⟩ₖ ∈ (reals : V) :=
      (hW.value_isMetricOn hi).value_mem_reals hc hxiSpace
    have hmarginPos : realLT realZero margin := by
      dsimp [margin]
      exact (realLT_iff_realZero_LT_add_neg (V := V) hdcxi hε.2.1).1 hcxi
    let η : V := realMin margin (realOne : V)
    have hηPos : realLT realZero η := by
      dsimp [η]
      exact realMin_pos (V := V) hmarginPos (realZero_lt_realOne (V := V))
    refine ⟨metricBall D X x η, metricBall_mem_basis (d := D) hxX hηPos, ?_, ?_⟩
    · exact (mem_metricBall_iff (d := D) (X := X) (x := x) (ε := η) (y := x)).2
        ⟨hxX, by simpa [hD.zero x hxX] using hηPos⟩
    · intro y hyBall
      rcases (mem_metricBall_iff (d := D) (X := X) (x := x) (ε := η) (y := y)).mp
        hyBall with ⟨hyX, hDxy⟩
      have hyCarrier : y ∈ metricSequenceProductCarrier W := by
        rw [hXeq]
        exact hyX
      have hyiSpace : y ‘ i ∈ Metric.space (W ‘ i) :=
        MetricSequenceProductCarrier.value_mem_space hyCarrier hi
      have hcoordLeSup :
          realLE (metricSequenceProductCoordinateDistance W x y i)
            (⋃ˢ metricSequenceProductDistanceSet W x y) :=
        metricSequenceProductCoordinateDistance_le_sUnion
          (V := V) hW hxCarrier hyCarrier hi
      have hcoordLeD :
          realLE (metricSequenceProductCoordinateDistance W x y i)
            (D ‘ ⟨x, y⟩ₖ) := by
        dsimp [D]
        rw [metricSequenceProductDistance_value (V := V) hW hxCarrier hyCarrier]
        exact hcoordLeSup
      have hcoordLtη :
          realLT (metricSequenceProductCoordinateDistance W x y i) η :=
        realLT_of_realLE_of_realLT (V := V) hcoordLeD hDxy
      have hdistReal :
          (Metric.distance (W ‘ i)) ‘ ⟨x ‘ i, y ‘ i⟩ₖ ∈ (reals : V) :=
        (hW.value_isMetricOn hi).value_mem_reals hxiSpace hyiSpace
      have hηleOne : realLE η (realOne : V) := by
        dsimp [η]
        exact realMin_le_right (V := V) hmarginPos.2.1
          (realOne_mem_reals (V := V))
      have hminLt :
          realLT
            (realMin ((Metric.distance (W ‘ i)) ‘ ⟨x ‘ i, y ‘ i⟩ₖ)
              (realOne : V)) η := by
        simpa [metricSequenceProductCoordinateDistance] using hcoordLtη
      have hdxyLtη :
          realLT ((Metric.distance (W ‘ i)) ‘ ⟨x ‘ i, y ‘ i⟩ₖ) η :=
        realLT_of_realMin_lt_of_le_right (V := V) hdistReal
          (realOne_mem_reals (V := V)) hminLt hηleOne
      have hyiBall :
          y ‘ i ∈ metricBall (Metric.distance (W ‘ i)) (Metric.space (W ‘ i))
            (x ‘ i) η :=
        (mem_metricBall_iff (d := Metric.distance (W ‘ i))
          (X := Metric.space (W ‘ i)) (x := x ‘ i) (ε := η)
          (y := y ‘ i)).2 ⟨hyiSpace, hdxyLtη⟩
      have hηleMargin :
          realLE η
            (realAdd ε
              (realNeg ((Metric.distance (W ‘ i)) ‘ ⟨c, x ‘ i⟩ₖ))) := by
        dsimp [η, margin]
        exact realMin_le_left (V := V) hmarginPos.2.1
          (realOne_mem_reals (V := V))
      have hyiB :
          y ‘ i ∈ metricBall (Metric.distance (W ‘ i)) (Metric.space (W ‘ i))
            c ε :=
        (hW.value_isMetricOn hi).metricBall_subset_of_radius_le_sub
          hc hxiSpace hcxi hηleMargin (y ‘ i) hyiBall
      exact (mem_productCylinder_iff (F := F) (I := (ω : V))
        (i := i) (U := U) (f := y)).2
          ⟨hyX, hBsub (y ‘ i) hyiB⟩

lemma weightedMetricSequenceProduct_metricTopology_eq_productTopology {M : V}
    (hM : IsMetricSpaceSequence M) :
    metricTopology (Metric.distance (weightedMetricSequenceProduct M))
        (Metric.space (weightedMetricSequenceProduct M)) =
      productTopology (metricTopologicalSpaceSequence M) (ω : V) := by
  rw [Metric.distance_weightedMetricSequenceProduct,
    Metric.space_weightedMetricSequenceProduct]
  calc
    metricTopology (metricSequenceProductDistance (weightedMetricSpaceSequence M))
        (metricSequenceProductCarrier (weightedMetricSpaceSequence M))
        = productTopology
            (metricTopologicalSpaceSequence (weightedMetricSpaceSequence M))
            (ω : V) :=
          weightedMetricSequenceProduct_metricTopology_eq_productTopology_weighted
            (V := V) hM
    _ = productTopology (metricTopologicalSpaceSequence M) (ω : V) :=
          productTopology_metricTopologicalSpaceSequence_weightedMetricSpaceSequence_eq
            (V := V) hM

/-- A Cauchy sequence for the metric `d` on `X` is a sequence in `X` whose tails
are eventually contained in every positive `d`-ball around each other. -/
def IsCauchySequence (d X s : V) : Prop :=
  IsSequenceIn (metricTopologicalSpace d X) s ∧
  ∀ ε : V, realLT realZero ε →
    ∃ N : V, N ∈ (ω : V) ∧
      ∀ m : V, m ∈ (ω : V) → N ⊆ m →
      ∀ n : V, n ∈ (ω : V) → N ⊆ n →
        realLT (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) ε

instance IsCauchySequence.definable : ℒₛₑₜ-relation₃[V] IsCauchySequence := by
  letI : ℒₛₑₜ-function₂[V] value := value.definable
  change ℒₛₑₜ-relation₃[V] (fun d X s ↦
    IsSequenceIn (metricTopologicalSpace d X) s ∧
    ∀ ε : V, realLT realZero ε →
      ∃ N : V, N ∈ (ω : V) ∧
        ∀ m : V, m ∈ (ω : V) → N ⊆ m →
        ∀ n : V, n ∈ (ω : V) → N ⊆ n →
          realLT (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) ε)
  definability

namespace IsCauchySequence

omit [V ⊧ₘ* 𝗭𝗙] in
lemma sequence {d X s : V} (h : IsCauchySequence d X s) :
    IsSequenceIn (metricTopologicalSpace d X) s := h.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma eventually_close {d X s ε : V} (h : IsCauchySequence d X s)
    (hε : realLT realZero ε) :
    ∃ N : V, N ∈ (ω : V) ∧
      ∀ m : V, m ∈ (ω : V) → N ⊆ m →
      ∀ n : V, n ∈ (ω : V) → N ⊆ n →
        realLT (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) ε :=
  h.2 ε hε

omit [V ⊧ₘ* 𝗭𝗙] in
lemma value_mem_space {d X s n : V} (h : IsCauchySequence d X s)
    (hn : n ∈ (ω : V)) :
    s ‘ n ∈ X := by
  simpa using h.sequence.value_mem_space hn

end IsCauchySequence

/-- A metric `d` on `X` is complete when every `d`-Cauchy sequence converges in
the topology induced by `d`. -/
def IsCompleteMetricOn (d X : V) : Prop :=
  IsMetricOn d X ∧
  ∀ s : V, IsCauchySequence d X s → HasSequenceLimit (metricTopologicalSpace d X) s

instance IsCompleteMetricOn.definable : ℒₛₑₜ-relation[V] IsCompleteMetricOn := by
  change ℒₛₑₜ-relation[V] (fun d X ↦
    IsMetricOn d X ∧
    ∀ s : V, IsCauchySequence d X s → HasSequenceLimit (metricTopologicalSpace d X) s)
  definability

namespace IsCompleteMetricOn

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isMetricOn {d X : V} (h : IsCompleteMetricOn d X) :
    IsMetricOn d X := h.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma cauchy_has_limit {d X s : V} (h : IsCompleteMetricOn d X)
    (hs : IsCauchySequence d X s) :
    HasSequenceLimit (metricTopologicalSpace d X) s :=
  h.2 s hs

/-- A supplied Cauchy sequence has a unique limit satisfying every closed
constraint in which its tail lies. The same sequence witnesses all constraints;
there is no selection of points from a family of closed sets. -/
lemma existsUnique_limit_mem_closed_constraints {d X s C : V}
    (h : IsCompleteMetricOn d X) (hs : IsCauchySequence d X s)
    (hC : ∀ F ∈ C, IsClosed (metricTopologicalSpace d X) F)
    (hTail : ∀ F ∈ C, ∃ N ∈ (ω : V),
      ∀ n ∈ (ω : V), N ⊆ n → s ‘ n ∈ F) :
    ∃! x : V, IsSequenceLimit (metricTopologicalSpace d X) s x ∧
      ∀ F ∈ C, x ∈ F := by
  rcases h.cauchy_has_limit hs with ⟨x, hx⟩
  refine ExistsUnique.intro x ⟨hx, ?_⟩ ?_
  · intro F hFC
    exact hx.mem_closed_of_eventually_mem (hC F hFC) (hTail F hFC)
  · intro y hy
    exact isSequenceLimit_unique_of_isHausdorff
      (metricTopologicalSpace_isHausdorff h.isMetricOn) hy.1 hx

end IsCompleteMetricOn

/-- A metric space is complete when its stored metric is complete on its stored
space. -/
def IsCompleteMetricSpace (M : V) : Prop :=
  IsCompleteMetricOn (Metric.distance M) (Metric.space M)

instance IsCompleteMetricSpace.definable : ℒₛₑₜ-predicate[V] IsCompleteMetricSpace := by
  change ℒₛₑₜ-predicate[V] (fun M ↦
    IsCompleteMetricOn (Metric.distance M) (Metric.space M))
  definability

namespace IsCompleteMetricSpace

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isMetricSpace {M : V} (h : IsCompleteMetricSpace M) :
    IsMetricSpace M := h.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma cauchy_has_limit {M s : V} (h : IsCompleteMetricSpace M)
    (hs : IsCauchySequence (Metric.distance M) (Metric.space M) s) :
    HasSequenceLimit (Metric.topologicalSpace M) s := by
  simpa [Metric.topologicalSpace] using h.2 s hs

end IsCompleteMetricSpace

lemma isCauchySequence_of_boundedMetric {d X s : V} (h : IsMetricOn d X)
    (hs : IsCauchySequence (boundedMetric d X) X s) :
    IsCauchySequence d X s := by
  constructor
  · simpa [boundedMetric_metricTopologicalSpace_eq (V := V) h] using hs.sequence
  · intro ε hε
    let δ : V := realMin ε (realOne : V)
    have hδPos : realLT realZero δ := by
      dsimp [δ]
      exact realMin_pos (V := V) hε (realZero_lt_realOne (V := V))
    have hδleε : realLE δ ε := by
      dsimp [δ]
      exact realMin_le_left (V := V) hε.2.1 (realOne_mem_reals (V := V))
    have hδleOne : realLE δ (realOne : V) := by
      dsimp [δ]
      exact realMin_le_right (V := V) hε.2.1 (realOne_mem_reals (V := V))
    rcases hs.eventually_close hδPos with ⟨N, hNω, hN⟩
    refine ⟨N, hNω, ?_⟩
    intro m hmω hNm n hnω hNn
    have hsm : s ‘ m ∈ X := hs.value_mem_space hmω
    have hsn : s ‘ n ∈ X := hs.value_mem_space hnω
    have hBounded :
        realLT ((boundedMetric d X) ‘ ⟨s ‘ m, s ‘ n⟩ₖ) δ :=
      hN m hmω hNm n hnω hNn
    have hmin :
        realLT (realMin (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) (realOne : V)) δ := by
      simpa [boundedMetric_value (V := V) h hsm hsn] using hBounded
    have hdistReal : d ‘ ⟨s ‘ m, s ‘ n⟩ₖ ∈ (reals : V) :=
      h.value_mem_reals hsm hsn
    have hdistδ : realLT (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) δ :=
      realLT_of_realMin_lt_of_le_right (V := V) hdistReal
        (realOne_mem_reals (V := V)) hmin hδleOne
    exact realLT_of_realLT_of_realLE (V := V) hdistδ hδleε

lemma boundedMetric_isCompleteMetricOn {d X : V} (h : IsCompleteMetricOn d X) :
    IsCompleteMetricOn (boundedMetric d X) X := by
  refine ⟨boundedMetric_isMetricOn (V := V) h.isMetricOn, ?_⟩
  intro s hs
  rcases h.cauchy_has_limit (isCauchySequence_of_boundedMetric (V := V) h.isMetricOn hs) with
    ⟨x, hx⟩
  exact ⟨x, by
    simpa [boundedMetric_metricTopologicalSpace_eq (V := V) h.isMetricOn] using hx⟩

lemma isCauchySequence_of_scaledMetric {c d X s : V} (h : IsMetricOn d X)
    (hcPos : realLT realZero c)
    (hs : IsCauchySequence (scaledMetric c d X) X s) :
    IsCauchySequence d X s := by
  constructor
  · simpa [scaledMetric_metricTopologicalSpace_eq (V := V) h hcPos] using hs.sequence
  · intro ε hε
    let δ : V := realMul c ε
    have hδPos : realLT realZero δ := by
      dsimp [δ]
      exact realMul_pos (V := V) hcPos hε
    rcases hs.eventually_close hδPos with ⟨N, hNω, hN⟩
    refine ⟨N, hNω, ?_⟩
    intro m hmω hNm n hnω hNn
    have hsm : s ‘ m ∈ X := hs.value_mem_space hmω
    have hsn : s ‘ n ∈ X := hs.value_mem_space hnω
    have hc : c ∈ (reals : V) := hcPos.2.1
    have hcNe : c ≠ realZero := real_ne_zero_of_pos (V := V) hcPos
    have hinvPos : realLT realZero (realInv c) := realInv_pos (V := V) hcPos
    have hinv : realInv c ∈ (reals : V) := hinvPos.2.1
    have hdistReal : d ‘ ⟨s ‘ m, s ‘ n⟩ₖ ∈ (reals : V) :=
      h.value_mem_reals hsm hsn
    have hScaled :
        realLT (realMul c (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ)) δ := by
      have hclose := hN m hmω hNm n hnω hNn
      simpa [δ, scaledMetric_value (V := V) h hc hsm hsn] using hclose
    have hmul := realLT_mul_right_of_pos (V := V) hScaled hinvPos
    have hleft :
        realMul (realMul c (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ)) (realInv c) =
          d ‘ ⟨s ‘ m, s ‘ n⟩ₖ := by
      calc
        realMul (realMul c (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ)) (realInv c)
            = realMul (realMul (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) c) (realInv c) := by
                rw [realMul_comm (V := V) hc hdistReal]
        _ = realMul (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) (realMul c (realInv c)) := by
                rw [realMul_assoc (V := V) hdistReal hc hinv]
        _ = realMul (d ‘ ⟨s ‘ m, s ‘ n⟩ₖ) realOne := by
                rw [realMul_inv_right (V := V) hc hcNe]
        _ = d ‘ ⟨s ‘ m, s ‘ n⟩ₖ := by
                rw [realMul_one_right (V := V) hdistReal]
    have hright : realMul δ (realInv c) = ε := by
      calc
        realMul δ (realInv c) = realMul (realMul c ε) (realInv c) := by rfl
        _ = realMul (realMul ε c) (realInv c) := by
                rw [realMul_comm (V := V) hc hε.2.1]
        _ = realMul ε (realMul c (realInv c)) := by
                rw [realMul_assoc (V := V) hε.2.1 hc hinv]
        _ = realMul ε realOne := by
                rw [realMul_inv_right (V := V) hc hcNe]
        _ = ε := by
                rw [realMul_one_right (V := V) hε.2.1]
    simpa [hleft, hright] using hmul

lemma scaledMetric_isCompleteMetricOn {c d X : V} (h : IsCompleteMetricOn d X)
    (hcPos : realLT realZero c) :
    IsCompleteMetricOn (scaledMetric c d X) X := by
  refine ⟨scaledMetric_isMetricOn (V := V) h.isMetricOn hcPos, ?_⟩
  intro s hs
  rcases h.cauchy_has_limit
      (isCauchySequence_of_scaledMetric (V := V) h.isMetricOn hcPos hs) with
    ⟨x, hx⟩
  exact ⟨x, by
    simpa [scaledMetric_metricTopologicalSpace_eq (V := V) h.isMetricOn hcPos] using hx⟩

lemma weightedMetricSpaceAt_isCompleteMetricSpace {M n : V}
    (hn : n ∈ (ω : V))
    (hComplete : IsCompleteMetricSpace (M ‘ n)) :
    IsCompleteMetricSpace (weightedMetricSpaceAt M n) := by
  let X : V := Metric.space (M ‘ n)
  let d : V := Metric.distance (M ‘ n)
  let ρ : V := boundedMetric d X
  have hρComplete : IsCompleteMetricOn ρ X := by
    dsimp [ρ, d, X]
    exact boundedMetric_isCompleteMetricOn (V := V) hComplete
  have hσComplete :
      IsCompleteMetricOn (scaledMetric (metricSequenceWeight n) ρ X) X := by
    exact scaledMetric_isCompleteMetricOn (V := V) hρComplete
      (metricSequenceWeight_pos (V := V) hn)
  change IsCompleteMetricOn
    (Metric.distance (weightedMetricSpaceAt M n))
    (Metric.space (weightedMetricSpaceAt M n))
  simpa [weightedMetricSpaceAt, X, d, ρ] using hσComplete

/-- A metric `d` on `X` is Polish when it is complete and its induced topology is
separable. -/
def IsPolishMetricOn (d X : V) : Prop :=
  IsCompleteMetricOn d X ∧ IsSeparable (metricTopologicalSpace d X)

instance IsPolishMetricOn.definable : ℒₛₑₜ-relation[V] IsPolishMetricOn := by
  change ℒₛₑₜ-relation[V] (fun d X ↦
    IsCompleteMetricOn d X ∧ IsSeparable (metricTopologicalSpace d X))
  definability

namespace IsPolishMetricOn

omit [V ⊧ₘ* 𝗭𝗙] in
lemma complete {d X : V} (h : IsPolishMetricOn d X) :
    IsCompleteMetricOn d X := h.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma separable {d X : V} (h : IsPolishMetricOn d X) :
    IsSeparable (metricTopologicalSpace d X) := h.2

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isMetricOn {d X : V} (h : IsPolishMetricOn d X) :
    IsMetricOn d X := h.complete.isMetricOn

lemma secondCountable {d X : V} (h : IsPolishMetricOn d X) :
    IsSecondCountable (metricTopologicalSpace d X) :=
  metricTopologicalSpace_secondCountable_of_separable h.isMetricOn h.separable

end IsPolishMetricOn

/-- A metric space is Polish when its stored metric is complete and separable. -/
def IsPolishMetricSpace (M : V) : Prop :=
  IsPolishMetricOn (Metric.distance M) (Metric.space M)

instance IsPolishMetricSpace.definable : ℒₛₑₜ-predicate[V] IsPolishMetricSpace := by
  change ℒₛₑₜ-predicate[V] (fun M ↦
    IsPolishMetricOn (Metric.distance M) (Metric.space M))
  definability

namespace IsPolishMetricSpace

omit [V ⊧ₘ* 𝗭𝗙] in
lemma complete {M : V} (h : IsPolishMetricSpace M) :
    IsCompleteMetricSpace M := h.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma separable {M : V} (h : IsPolishMetricSpace M) :
    IsSeparable (Metric.topologicalSpace M) := by
  simpa [Metric.topologicalSpace] using h.2

omit [V ⊧ₘ* 𝗭𝗙] in
lemma isMetricSpace {M : V} (h : IsPolishMetricSpace M) :
    IsMetricSpace M := h.complete.isMetricSpace

lemma secondCountable {M : V} (h : IsPolishMetricSpace M) :
    IsSecondCountable (Metric.topologicalSpace M) := by
  have hsep :
      IsSeparable (metricTopologicalSpace (Metric.distance M) (Metric.space M)) := by
    simpa [Metric.topologicalSpace] using h.separable
  simpa [Metric.topologicalSpace] using
    metricTopologicalSpace_secondCountable_of_separable
      (d := Metric.distance M) (X := Metric.space M)
      h.isMetricSpace.isMetricOn hsep

end IsPolishMetricSpace

lemma isSequenceLimit_of_metric_tendsto {d X s x : V} (h : IsMetricOn d X)
    (hs : IsSequenceIn (metricTopologicalSpace d X) s) (hx : x ∈ X)
    (hlim : ∀ ε : V, realLT realZero ε →
      ∃ N : V, N ∈ (ω : V) ∧
        ∀ n : V, n ∈ (ω : V) → N ⊆ n → realLT (d ‘ ⟨x, s ‘ n⟩ₖ) ε) :
    IsSequenceLimit (metricTopologicalSpace d X) s x := by
  refine ⟨hs, by simpa using hx, ?_⟩
  intro U hU hxU
  have hBasisFor : IsBasisFor (metricTopologicalSpace d X) (metricBasis d X) := by
    refine ⟨by simpa using h.metricBasis_isBasis, ?_⟩
    simp [metricTopology]
  rcases hBasisFor.exists_subset_of_open hU hxU with ⟨Z, hZB, hxZ, hZU⟩
  rcases (mem_metricBasis_iff (d := d) (X := X) (U := Z)).mp hZB with
    ⟨_hZsub, a, ha, ε, hε, hZeq⟩
  have hxBall : x ∈ metricBall d X a ε := by
    simpa [hZeq] using hxZ
  rcases (mem_metricBall_iff (d := d) (X := X) (x := a) (ε := ε) (y := x)).mp
      hxBall with ⟨_hxX, hax⟩
  let η : V := realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))
  have hdax : d ‘ ⟨a, x⟩ₖ ∈ (reals : V) := h.value_mem_reals ha hx
  have hηPos : realLT realZero η := by
    dsimp [η]
    exact (realLT_iff_realZero_LT_add_neg (V := V) hdax hε.2.1).1 hax
  rcases hlim η hηPos with ⟨N, hNω, hN⟩
  refine ⟨N, hNω, ?_⟩
  intro n hnω hNn
  have hsnX : s ‘ n ∈ X := by
    simpa using hs.value_mem_space hnω
  have hsnBall : s ‘ n ∈ metricBall d X x η :=
    (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := η) (y := s ‘ n)).2
      ⟨hsnX, hN n hnω hNn⟩
  have hηle : realLE η (realAdd ε (realNeg (d ‘ ⟨a, x⟩ₖ))) := by
    dsimp [η]
    exact realLE_refl (V := V) hηPos.2.1
  have hballSub : metricBall d X x η ⊆ metricBall d X a ε :=
    h.metricBall_subset_of_radius_le_sub ha hx hax hηle
  exact hZU (s ‘ n) (by
    rw [hZeq]
    exact hballSub (s ‘ n) hsnBall)

lemma metric_tendsto_of_isSequenceLimit {d X s x : V} (h : IsMetricOn d X)
    (hx : IsSequenceLimit (metricTopologicalSpace d X) s x) :
    ∀ ε : V, realLT realZero ε →
      ∃ N : V, N ∈ (ω : V) ∧
        ∀ n : V, n ∈ (ω : V) → N ⊆ n → realLT (d ‘ ⟨x, s ‘ n⟩ₖ) ε := by
  intro ε hε
  let U : V := metricBall d X x ε
  have hxX : x ∈ X := by
    simpa using hx.point_mem_space
  have hUopen : U ∈ Topology.topology (metricTopologicalSpace d X) := by
    rw [topology_metricTopologicalSpace, metricTopology]
    exact h.metricBasis_isBasis.mem_basisTopology
      (metricBall_mem_basis (d := d) hxX hε)
  have hxU : x ∈ U := by
    have hzero : d ‘ ⟨x, x⟩ₖ = realZero := h.zero x hxX
    exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := ε) (y := x)).2
      ⟨hxX, by simpa [hzero] using hε⟩
  rcases hx.eventually_mem_open hUopen hxU with ⟨N, hNω, hN⟩
  refine ⟨N, hNω, ?_⟩
  intro n hnω hNn
  have hsnU : s ‘ n ∈ U := hN n hnω hNn
  exact (mem_metricBall_iff (d := d) (X := X) (x := x) (ε := ε) (y := s ‘ n)).mp
    hsnU |>.2

lemma discreteMetric_isCompleteMetricOn (X : V) :
    IsCompleteMetricOn (discreteMetric X) X := by
  refine ⟨discreteMetric_isMetricOn (V := V) X, ?_⟩
  intro s hs
  rcases hs.eventually_close (realZero_lt_realOne (V := V)) with
    ⟨N, hNω, hNclose⟩
  let x : V := s ‘ N
  have hx : x ∈ X := by
    dsimp [x]
    exact hs.value_mem_space hNω
  refine ⟨x, ?_⟩
  refine isSequenceLimit_of_metric_tendsto (V := V)
    (discreteMetric_isMetricOn (V := V) X) hs.sequence hx ?_
  intro ε hε
  refine ⟨N, hNω, ?_⟩
  intro n hnω hNn
  have hsn : s ‘ n ∈ X := hs.value_mem_space hnω
  have hclose :
      realLT ((discreteMetric X) ‘ ⟨s ‘ N, s ‘ n⟩ₖ) realOne :=
    hNclose N hNω (fun z hz => hz) n hnω hNn
  have hsN_eq : s ‘ N = s ‘ n := by
    by_cases hEq : s ‘ N = s ‘ n
    · exact hEq
    · have hone : (discreteMetric X) ‘ ⟨s ‘ N, s ‘ n⟩ₖ = realOne :=
        discreteMetric_value_ne (V := V) hx hsn hEq
      have hlt : realLT (realOne : V) (realOne : V) := by
        simpa [hone] using hclose
      exact False.elim (realLT_irrefl (V := V) hlt)
  have hdistZero : (discreteMetric X) ‘ ⟨x, s ‘ n⟩ₖ = realZero := by
    dsimp [x]
    rw [hsN_eq]
    exact discreteMetric_value_self (V := V) hsn
  simpa [hdistZero] using hε

lemma discreteMetricSpace_isCompleteMetricSpace (X : V) :
    IsCompleteMetricSpace (discreteMetricSpace X) := by
  change IsCompleteMetricOn (Metric.distance (discreteMetricSpace X))
    (Metric.space (discreteMetricSpace X))
  rw [Metric.distance_discreteMetricSpace, Metric.space_discreteMetricSpace]
  exact discreteMetric_isCompleteMetricOn (V := V) X

/-- The pointwise limit candidate for a product sequence, obtained by taking
the Hausdorff sequence limit in each coordinate. -/
noncomputable def metricSequenceProductLimit [V ⊧ₘ* 𝗭𝗙] (M s : V) : V := by
  classical
  let F : V → V := fun i ↦
    sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i)
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun i ↦
      sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i))
    definability
  exact Classical.choose <|
    replacement_graph_exists_on_of_definableFunction
      (X := (ω : V)) (F := F) hFdef

set_option linter.unusedSectionVars false in
lemma metricSequenceProductLimit_spec [V ⊧ₘ* 𝗭𝗙] (M s : V) :
    IsFunction (metricSequenceProductLimit M s) ∧
      domain (metricSequenceProductLimit M s) = (ω : V) ∧
      ∀ i ∈ (ω : V), ∀ y,
        ⟨i, y⟩ₖ ∈ metricSequenceProductLimit M s ↔
          y = sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) := by
  classical
  let F : V → V := fun i ↦
    sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i)
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun i ↦
      sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i))
    definability
  simpa [metricSequenceProductLimit, F] using
    (Classical.choose_spec <|
      replacement_graph_exists_on_of_definableFunction
        (X := (ω : V)) (F := F) hFdef)

set_option linter.unusedSectionVars false in
lemma metricSequenceProductLimit_value [V ⊧ₘ* 𝗭𝗙] (M s i : V) (hi : i ∈ (ω : V)) :
    (metricSequenceProductLimit M s) ‘ i =
      sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) := by
  have hspec := metricSequenceProductLimit_spec (V := V) M s
  letI : IsFunction (metricSequenceProductLimit M s) := hspec.1
  have hdom : i ∈ domain (metricSequenceProductLimit M s) := by
    simpa [hspec.2.1] using hi
  exact (IsFunction.value_eq_iff_kpair_mem
    (f := metricSequenceProductLimit M s) (x := i)
    (y := sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i))
    hdom).2
      ((hspec.2.2 i hi
        (sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i))).2 rfl)

set_option linter.unusedSectionVars false in
lemma metricSequenceProductLimit_mem_function [V ⊧ₘ* 𝗭𝗙] {M s Y : V}
    (hY : ∀ i : V, i ∈ (ω : V) →
      sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) ∈ Y) :
    metricSequenceProductLimit M s ∈ Y ^ (ω : V) := by
  have hspec := metricSequenceProductLimit_spec (V := V) M s
  letI : IsFunction (metricSequenceProductLimit M s) := hspec.1
  refine mem_function.intro ?_ ?_
  · intro p hp
    have hfun : metricSequenceProductLimit M s ∈
        range (metricSequenceProductLimit M s) ^ domain (metricSequenceProductLimit M s) :=
      IsFunction.mem_function (metricSequenceProductLimit M s)
    have hpProd := subset_prod_of_mem_function hfun p hp
    rcases mem_prod_iff.mp hpProd with ⟨i, hiDom, y, _hyRange, hpEq⟩
    subst hpEq
    have hiω : i ∈ (ω : V) := by
      simpa [hspec.2.1] using hiDom
    have hyEq :
        y = sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) :=
      (hspec.2.2 i hiω y).1 hp
    exact mem_prod_iff.mpr ⟨i, hiω, y, by simpa [hyEq] using hY i hiω, rfl⟩
  · intro i hiω
    refine ExistsUnique.intro
      (sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i))
      ((hspec.2.2 i hiω
        (sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i))).2 rfl) ?_
    intro y hy
    exact (hspec.2.2 i hiω y).1 hy

lemma coordinateSequence_isSequenceIn_metricSequenceProduct {M s i : V}
    (hs : IsSequenceIn
      (metricTopologicalSpace (metricSequenceProductDistance M)
        (metricSequenceProductCarrier M)) s)
    (hi : i ∈ (ω : V)) :
    IsSequenceIn (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) := by
  have hmem : coordinateSequence s i ∈ Metric.space (M ‘ i) ^ (ω : V) := by
    apply coordinateSequence_mem_function
    intro n hn
    have hsnCarrier : s ‘ n ∈ metricSequenceProductCarrier M := by
      simpa using hs.value_mem_space hn
    exact MetricSequenceProductCarrier.value_mem_space hsnCarrier hi
  simpa [IsSequenceIn, Metric.topologicalSpace] using hmem

lemma coordinateSequence_isCauchy_of_metricSequenceProduct {M s i : V}
    (hM : IsMetricSpaceSequence M)
    (hs : IsCauchySequence (metricSequenceProductDistance M)
      (metricSequenceProductCarrier M) s)
    (hi : i ∈ (ω : V)) :
    IsCauchySequence (Metric.distance (M ‘ i)) (Metric.space (M ‘ i))
      (coordinateSequence s i) := by
  constructor
  · simpa [Metric.topologicalSpace] using
      coordinateSequence_isSequenceIn_metricSequenceProduct (V := V) hs.sequence hi
  · intro ε hε
    let δ : V := realMin ε (realOne : V)
    have hδPos : realLT realZero δ := by
      dsimp [δ]
      exact realMin_pos (V := V) hε (realZero_lt_realOne (V := V))
    have hδleε : realLE δ ε := by
      dsimp [δ]
      exact realMin_le_left (V := V) hε.2.1 (realOne_mem_reals (V := V))
    have hδleOne : realLE δ (realOne : V) := by
      dsimp [δ]
      exact realMin_le_right (V := V) hε.2.1 (realOne_mem_reals (V := V))
    rcases hs.eventually_close hδPos with ⟨N, hNω, hNclose⟩
    refine ⟨N, hNω, ?_⟩
    intro m hmω hNm n hnω hNn
    have hsm : s ‘ m ∈ metricSequenceProductCarrier M := hs.value_mem_space hmω
    have hsn : s ‘ n ∈ metricSequenceProductCarrier M := hs.value_mem_space hnω
    have hDlt : realLT ((metricSequenceProductDistance M) ‘ ⟨s ‘ m, s ‘ n⟩ₖ) δ :=
      hNclose m hmω hNm n hnω hNn
    have hSupLt :
        realLT (⋃ˢ metricSequenceProductDistanceSet M (s ‘ m) (s ‘ n)) δ := by
      simpa [metricSequenceProductDistance_value (V := V) hM hsm hsn] using hDlt
    have hcoordLeSup :
        realLE (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i)
          (⋃ˢ metricSequenceProductDistanceSet M (s ‘ m) (s ‘ n)) :=
      metricSequenceProductCoordinateDistance_le_sUnion (V := V) hM hsm hsn hi
    have hcoordLtδ :
        realLT (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i) δ :=
      realLT_of_realLE_of_realLT (V := V) hcoordLeSup hSupLt
    have hsmi : (s ‘ m) ‘ i ∈ Metric.space (M ‘ i) :=
      MetricSequenceProductCarrier.value_mem_space hsm hi
    have hsni : (s ‘ n) ‘ i ∈ Metric.space (M ‘ i) :=
      MetricSequenceProductCarrier.value_mem_space hsn hi
    have hdistReal :
        (Metric.distance (M ‘ i)) ‘ ⟨(s ‘ m) ‘ i, (s ‘ n) ‘ i⟩ₖ ∈ (reals : V) :=
      (hM.value_isMetricOn hi).value_mem_reals hsmi hsni
    have hdistLtδ :
        realLT ((Metric.distance (M ‘ i)) ‘ ⟨(s ‘ m) ‘ i, (s ‘ n) ‘ i⟩ₖ) δ := by
      apply realLT_of_realMin_lt_of_le_right (V := V)
        hdistReal (realOne_mem_reals (V := V))
      · simpa [metricSequenceProductCoordinateDistance] using hcoordLtδ
      · exact hδleOne
    have hdistLtε :
        realLT ((Metric.distance (M ‘ i)) ‘ ⟨(s ‘ m) ‘ i, (s ‘ n) ‘ i⟩ₖ) ε :=
      realLT_of_realLT_of_realLE (V := V) hdistLtδ hδleε
    simpa [coordinateSequence_value (V := V) s i m hmω,
      coordinateSequence_value (V := V) s i n hnω] using hdistLtε

omit [V ⊧ₘ* 𝗭𝗙] in
lemma exists_nat_common_superset {N K : V}
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V)) :
    ∃ L : V, L ∈ (ω : V) ∧ N ⊆ L ∧ K ⊆ L := by
  letI : IsOrdinal N := IsOrdinal.nat hN
  letI : IsOrdinal K := IsOrdinal.nat hK
  rcases IsOrdinal.subset_or_supset (α := N) (β := K) with hNK | hKN
  · exact ⟨K, hK, hNK, fun z hz => hz⟩
  · exact ⟨N, hN, fun z hz => hz, hKN⟩

set_option linter.unusedSectionVars false in
lemma metricSequenceProductLimit_coordinate_tendsto [V ⊧ₘ* 𝗭𝗙] {M s i : V}
    (hM : IsMetricSpaceSequence M)
    (hComplete : ∀ j : V, j ∈ (ω : V) → IsCompleteMetricSpace (M ‘ j))
    (hs : IsCauchySequence (metricSequenceProductDistance M)
      (metricSequenceProductCarrier M) s)
    (hi : i ∈ (ω : V)) :
    ∀ ε : V, realLT realZero ε →
      ∃ N : V, N ∈ (ω : V) ∧
        ∀ n : V, n ∈ (ω : V) → N ⊆ n →
          realLT ((Metric.distance (M ‘ i)) ‘
            ⟨(metricSequenceProductLimit M s) ‘ i, (s ‘ n) ‘ i⟩ₖ) ε := by
  have hcoordCauchy :
      IsCauchySequence (Metric.distance (M ‘ i)) (Metric.space (M ‘ i))
        (coordinateSequence s i) :=
    coordinateSequence_isCauchy_of_metricSequenceProduct (V := V) hM hs hi
  have hcoordHas :
      HasSequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) :=
    (hComplete i hi).cauchy_has_limit hcoordCauchy
  have hHaus : IsHausdorff (Metric.topologicalSpace (M ‘ i)) := by
    simpa [Metric.topologicalSpace] using
      metricTopologicalSpace_isHausdorff (V := V)
        (d := Metric.distance (M ‘ i)) (X := Metric.space (M ‘ i))
        (hM.value_isMetricOn hi)
  have hcoordLimit :
      IsSequenceLimit (metricTopologicalSpace (Metric.distance (M ‘ i))
        (Metric.space (M ‘ i))) (coordinateSequence s i)
        (sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i)) := by
    simpa [Metric.topologicalSpace] using
      sequenceLimit_spec (V := V) hHaus hcoordHas
  have htendsto :=
    metric_tendsto_of_isSequenceLimit (V := V) (hM.value_isMetricOn hi) hcoordLimit
  intro ε hε
  rcases htendsto ε hε with ⟨N, hNω, hN⟩
  refine ⟨N, hNω, ?_⟩
  intro n hnω hNn
  have hclose := hN n hnω hNn
  simpa [metricSequenceProductLimit_value (V := V) M s i hi,
    coordinateSequence_value (V := V) s i n hnω] using hclose

set_option linter.unusedSectionVars false in
lemma metricSequenceProductLimit_mem_carrier_of_complete_coordinates [V ⊧ₘ* 𝗭𝗙]
    {M s : V} (hM : IsMetricSpaceSequence M)
    (hComplete : ∀ i : V, i ∈ (ω : V) → IsCompleteMetricSpace (M ‘ i))
    (hs : IsCauchySequence (metricSequenceProductDistance M)
      (metricSequenceProductCarrier M) s) :
    metricSequenceProductLimit M s ∈ metricSequenceProductCarrier M := by
  have hlimitSpace :
      ∀ i : V, i ∈ (ω : V) →
        sequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) ∈
          Metric.space (M ‘ i) := by
    intro i hi
    have hcoordCauchy :
        IsCauchySequence (Metric.distance (M ‘ i)) (Metric.space (M ‘ i))
          (coordinateSequence s i) :=
      coordinateSequence_isCauchy_of_metricSequenceProduct (V := V) hM hs hi
    have hcoordHas :
        HasSequenceLimit (Metric.topologicalSpace (M ‘ i)) (coordinateSequence s i) :=
      (hComplete i hi).cauchy_has_limit hcoordCauchy
    have hHaus : IsHausdorff (Metric.topologicalSpace (M ‘ i)) := by
      simpa [Metric.topologicalSpace] using
        metricTopologicalSpace_isHausdorff (V := V)
          (d := Metric.distance (M ‘ i)) (X := Metric.space (M ‘ i))
          (hM.value_isMetricOn hi)
    have hlim := sequenceLimit_spec (V := V) hHaus hcoordHas
    simpa [Metric.topologicalSpace] using hlim.point_mem_space
  refine (mem_metricSequenceProductCarrier_iff
    (M := M) (f := metricSequenceProductLimit M s)).2 ?_
  refine ⟨?_, ?_⟩
  · apply metricSequenceProductLimit_mem_function (V := V)
    intro i hi
    exact hM.mem_metricSequenceSpaceUnion hi (hlimitSpace i hi)
  · intro i hi
    rw [metricSequenceProductLimit_value (V := V) M s i hi]
    exact hlimitSpace i hi

set_option linter.unusedSectionVars false in
lemma metricSequenceProduct_isCompleteMetricSpace [V ⊧ₘ* 𝗭𝗙] {M : V}
    (hM : IsMetricSpaceSequence M)
    (hComplete : ∀ i : V, i ∈ (ω : V) → IsCompleteMetricSpace (M ‘ i)) :
    IsCompleteMetricSpace (metricSequenceProduct M) := by
  change IsCompleteMetricOn (Metric.distance (metricSequenceProduct M))
    (Metric.space (metricSequenceProduct M))
  rw [Metric.distance_metricSequenceProduct, Metric.space_metricSequenceProduct]
  refine ⟨metricSequenceProductDistance_isMetricOn (V := V) hM, ?_⟩
  intro s hs
  let x : V := metricSequenceProductLimit M s
  have hxCarrier : x ∈ metricSequenceProductCarrier M := by
    dsimp [x]
    exact metricSequenceProductLimit_mem_carrier_of_complete_coordinates
      (V := V) hM hComplete hs
  refine ⟨x, ?_⟩
  refine isSequenceLimit_of_metric_tendsto (V := V)
    (metricSequenceProductDistance_isMetricOn (V := V) hM) hs.sequence hxCarrier ?_
  intro ε hε
  let δ : V := realMul ε (realHalf : V)
  let γ : V := realMul δ (realHalf : V)
  have hδPos : realLT realZero δ := by
    dsimp [δ]
    exact realMul_pos (V := V) hε (realHalf_pos (V := V))
  have hγPos : realLT realZero γ := by
    dsimp [γ]
    exact realMul_pos (V := V) hδPos (realHalf_pos (V := V))
  have hδltε : realLT δ ε := by
    dsimp [δ]
    exact realMul_half_lt_self (V := V) hε
  have hγAdd : realAdd γ γ = δ := by
    dsimp [γ]
    exact realMul_half_add_self (V := V) hδPos.2.1
  rcases hs.eventually_close hγPos with ⟨N₀, hN₀ω, hN₀close⟩
  refine ⟨N₀, hN₀ω, ?_⟩
  intro n hnω hN₀n
  have hsn : s ‘ n ∈ metricSequenceProductCarrier M := hs.value_mem_space hnω
  have hUpper :
      IsUpperBound (metricSequenceProductDistanceSet M x (s ‘ n)) δ := by
    refine ⟨hδPos.2.1, ?_⟩
    intro r hr
    rcases (mem_metricSequenceProductDistanceSet_iff (M := M) (f := x)
        (g := s ‘ n) (r := r)).mp hr with ⟨_hrReal, i, hiω, rfl⟩
    rcases metricSequenceProductLimit_coordinate_tendsto
        (V := V) (M := M) (s := s) (i := i) hM hComplete hs hiω γ hγPos with
      ⟨Ni, hNiω, hNi⟩
    rcases exists_nat_common_superset (V := V) hN₀ω hNiω with
      ⟨m, hmω, hN₀m, hNim⟩
    have hsm : s ‘ m ∈ metricSequenceProductCarrier M := hs.value_mem_space hmω
    have hlimDist :
        realLT ((Metric.distance (M ‘ i)) ‘ ⟨x ‘ i, (s ‘ m) ‘ i⟩ₖ) γ := by
      simpa [x] using hNi m hmω hNim
    have hxi : x ‘ i ∈ Metric.space (M ‘ i) :=
      MetricSequenceProductCarrier.value_mem_space hxCarrier hiω
    have hsmi : (s ‘ m) ‘ i ∈ Metric.space (M ‘ i) :=
      MetricSequenceProductCarrier.value_mem_space hsm hiω
    have hdistReal :
        (Metric.distance (M ‘ i)) ‘ ⟨x ‘ i, (s ‘ m) ‘ i⟩ₖ ∈ (reals : V) :=
      (hM.value_isMetricOn hiω).value_mem_reals hxi hsmi
    have hcoordLimLeDist :
        realLE (metricSequenceProductCoordinateDistance M x (s ‘ m) i)
          ((Metric.distance (M ‘ i)) ‘ ⟨x ‘ i, (s ‘ m) ‘ i⟩ₖ) := by
      dsimp [metricSequenceProductCoordinateDistance]
      exact realMin_le_left (V := V) hdistReal (realOne_mem_reals (V := V))
    have hcoordLimLtγ :
        realLT (metricSequenceProductCoordinateDistance M x (s ‘ m) i) γ :=
      realLT_of_realLE_of_realLT (V := V) hcoordLimLeDist hlimDist
    have hDmn :
        realLT ((metricSequenceProductDistance M) ‘ ⟨s ‘ m, s ‘ n⟩ₖ) γ :=
      hN₀close m hmω hN₀m n hnω hN₀n
    have hSupMn :
        realLT (⋃ˢ metricSequenceProductDistanceSet M (s ‘ m) (s ‘ n)) γ := by
      simpa [metricSequenceProductDistance_value (V := V) hM hsm hsn] using hDmn
    have hcoordMnLeSup :
        realLE (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i)
          (⋃ˢ metricSequenceProductDistanceSet M (s ‘ m) (s ‘ n)) :=
      metricSequenceProductCoordinateDistance_le_sUnion (V := V) hM hsm hsn hiω
    have hcoordMnLtγ :
        realLT (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i) γ :=
      realLT_of_realLE_of_realLT (V := V) hcoordMnLeSup hSupMn
    have htri :
        realLE (metricSequenceProductCoordinateDistance M x (s ‘ n) i)
          (realAdd (metricSequenceProductCoordinateDistance M x (s ‘ m) i)
            (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i)) :=
      metricSequenceProductCoordinateDistance_triangle (V := V) hM hxCarrier hsm hsn hiω
    have hcoordMnReal :
        metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i ∈ (reals : V) :=
      metricSequenceProductCoordinateDistance_mem_reals (V := V) hM hsm hsn hiω
    have hγReal : γ ∈ (reals : V) := hγPos.2.1
    have hsum₁ :
        realLT
          (realAdd (metricSequenceProductCoordinateDistance M x (s ‘ m) i)
            (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i))
          (realAdd γ
            (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i)) :=
      realLT_add_right (V := V) hcoordLimLtγ hcoordMnReal
    have hsum₂ :
        realLT
          (realAdd γ
            (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i))
          (realAdd γ γ) :=
      realLT_add_left (V := V) hγReal hcoordMnLtγ
    have hsumLt :
        realLT
          (realAdd (metricSequenceProductCoordinateDistance M x (s ‘ m) i)
            (metricSequenceProductCoordinateDistance M (s ‘ m) (s ‘ n) i))
          δ := by
      simpa [hγAdd] using realLT_trans (V := V) hsum₁ hsum₂
    have hcoordLtδ :
        realLT (metricSequenceProductCoordinateDistance M x (s ‘ n) i) δ :=
      realLT_of_realLE_of_realLT (V := V) htri hsumLt
    exact realLE_of_realLT (V := V) hcoordLtδ
  have hsupLeδ :
      realLE (⋃ˢ metricSequenceProductDistanceSet M x (s ‘ n)) δ :=
    sUnion_realLE_of_isUpperBound (V := V)
      (metricSequenceProductDistanceSet_nonempty (V := V) hM hxCarrier hsn) hUpper
  have hsupLtε :
      realLT (⋃ˢ metricSequenceProductDistanceSet M x (s ‘ n)) ε :=
    realLT_of_realLE_of_realLT (V := V) hsupLeδ hδltε
  simpa [metricSequenceProductDistance_value (V := V) hM hxCarrier hsn] using hsupLtε

set_option linter.unusedSectionVars false in
lemma weightedMetricSequenceProduct_isCompleteMetricSpace [V ⊧ₘ* 𝗭𝗙] {M : V}
    (hM : IsMetricSpaceSequence M)
    (hComplete : ∀ i : V, i ∈ (ω : V) → IsCompleteMetricSpace (M ‘ i)) :
    IsCompleteMetricSpace (weightedMetricSequenceProduct M) := by
  have hW : IsMetricSpaceSequence (weightedMetricSpaceSequence M) :=
    weightedMetricSpaceSequence_isMetricSpaceSequence (V := V) hM
  simpa [weightedMetricSequenceProduct] using
    metricSequenceProduct_isCompleteMetricSpace (V := V) (M := weightedMetricSpaceSequence M)
      hW (by
        intro i hi
        rw [weightedMetricSpaceSequence_value (V := V) M i hi]
        exact weightedMetricSpaceAt_isCompleteMetricSpace (V := V) hi (hComplete i hi))

/-- The constant indexed family whose every coordinate is the discrete metric
space on `X`. -/
noncomputable def constantDiscreteMetricFamily (X I : V) : V :=
  I ×ˢ ({discreteMetricSpace X} : V)

instance constantDiscreteMetricFamily.definable :
    ℒₛₑₜ-function₂[V] constantDiscreteMetricFamily := by
  change ℒₛₑₜ-function₂[V] (fun X I ↦ I ×ˢ ({discreteMetricSpace X} : V))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma constantDiscreteMetricFamily_mem_function (X I : V) :
    constantDiscreteMetricFamily X I ∈ ({discreteMetricSpace X} : V) ^ I := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    exact hp
  · intro i hi
    refine ExistsUnique.intro (discreteMetricSpace X) ?_ ?_
    · simp [constantDiscreteMetricFamily, mem_prod_iff, hi]
    · intro y hy
      rcases mem_prod_iff.mp hy with ⟨i', _hi', y', hy', hpair⟩
      have hyEq : y = y' := (kpair_inj hpair).2
      have hy'D : y' = discreteMetricSpace X := by simpa using hy'
      exact hyEq.trans hy'D

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma constantDiscreteMetricFamily_value (X I i : V) (hi : i ∈ I) :
    (constantDiscreteMetricFamily X I) ‘ i = discreteMetricSpace X := by
  have hf : constantDiscreteMetricFamily X I ∈ ({discreteMetricSpace X} : V) ^ I :=
    constantDiscreteMetricFamily_mem_function X I
  have hpair : ⟨i, discreteMetricSpace X⟩ₖ ∈ constantDiscreteMetricFamily X I := by
    simp [constantDiscreteMetricFamily, mem_prod_iff, hi]
  exact value_eq_of_kpair_mem hf hpair

lemma constantDiscreteMetricFamily_isMetricSpaceSequence (X : V) :
    IsMetricSpaceSequence (constantDiscreteMetricFamily X (ω : V)) := by
  have hf : constantDiscreteMetricFamily X (ω : V) ∈
      ({discreteMetricSpace X} : V) ^ (ω : V) :=
    constantDiscreteMetricFamily_mem_function X (ω : V)
  refine ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf, ?_⟩
  intro n hn
  have hval : (constantDiscreteMetricFamily X (ω : V)) ‘ n =
      discreteMetricSpace X :=
    constantDiscreteMetricFamily_value X (ω : V) n hn
  constructor
  · rw [hval]
    simp [discreteMetricSpace]
  · rw [hval]
    exact discreteMetricSpace_isMetricSpace (V := V) X

lemma metricTopologicalSpaceSequence_constantDiscreteMetricFamily_eq (X : V) :
    metricTopologicalSpaceSequence (constantDiscreteMetricFamily X (ω : V)) =
      constantDiscreteFamily X (ω : V) := by
  let M : V := constantDiscreteMetricFamily X (ω : V)
  let F : V := metricTopologicalSpaceSequence M
  let G : V := constantDiscreteFamily X (ω : V)
  have hspec := metricTopologicalSpaceSequence_spec (V := V) M
  letI : IsFunction F := hspec.1
  ext p
  constructor
  · intro hp
    have hfun : F ∈ range F ^ domain F := IsFunction.mem_function F
    rcases mem_prod_iff.mp (subset_prod_of_mem_function hfun p hp) with
      ⟨n, hnDom, y, _hyRange, rfl⟩
    have hnω : n ∈ (ω : V) := by
      simpa [F, hspec.2.1] using hnDom
    have hyEq : y = Metric.topologicalSpace (M ‘ n) :=
      (hspec.2.2 n hnω y).1 hp
    have hMval : M ‘ n = discreteMetricSpace X := by
      dsimp [M]
      exact constantDiscreteMetricFamily_value X (ω : V) n hnω
    have hyDisc : y = discreteSpace X := by
      rw [hyEq, hMval]
      exact Metric.topologicalSpace_discreteMetricSpace (V := V) X
    simp [constantDiscreteFamily, mem_prod_iff, hnω, hyDisc]
  · intro hp
    have hp' : p ∈ (ω : V) ×ˢ ({discreteSpace X} : V) := by
      simpa [G, constantDiscreteFamily] using hp
    rcases mem_prod_iff.mp hp' with ⟨n, hnω, y, hyDisc, rfl⟩
    have hyEq : y = discreteSpace X := by simpa using hyDisc
    have hMval : M ‘ n = discreteMetricSpace X := by
      dsimp [M]
      exact constantDiscreteMetricFamily_value X (ω : V) n hnω
    have hTarget : y = Metric.topologicalSpace (M ‘ n) := by
      rw [hyEq, hMval]
      exact (Metric.topologicalSpace_discreteMetricSpace (V := V) X).symm
    exact (hspec.2.2 n hnω y).2 hTarget

lemma constantDiscreteMetricFamily_weightedProduct_topologicalSpace_eq (X : V) :
    Metric.topologicalSpace
        (weightedMetricSequenceProduct (constantDiscreteMetricFamily X (ω : V))) =
      productTopologicalSpace (constantDiscreteFamily X (ω : V)) (ω : V) := by
  let M : V := constantDiscreteMetricFamily X (ω : V)
  have hM : IsMetricSpaceSequence M := by
    dsimp [M]
    exact constantDiscreteMetricFamily_isMetricSpaceSequence (V := V) X
  have hSeqEq :
      metricTopologicalSpaceSequence M = constantDiscreteFamily X (ω : V) := by
    dsimp [M]
    exact metricTopologicalSpaceSequence_constantDiscreteMetricFamily_eq (V := V) X
  have hSpace :
      Metric.space (weightedMetricSequenceProduct M) =
        productSpace (constantDiscreteFamily X (ω : V)) (ω : V) := by
    calc
      Metric.space (weightedMetricSequenceProduct M)
          = metricSequenceProductCarrier (weightedMetricSpaceSequence M) := by
              simp [weightedMetricSequenceProduct]
      _ = metricSequenceProductCarrier M :=
              metricSequenceProductCarrier_weightedMetricSpaceSequence_eq (V := V) hM
      _ = productSpace (metricTopologicalSpaceSequence M) (ω : V) :=
              metricSequenceProductCarrier_eq_productSpace_metricTopologicalSpaceSequence
                (V := V) hM
      _ = productSpace (constantDiscreteFamily X (ω : V)) (ω : V) := by
              rw [hSeqEq]
  have hTopology :
      metricTopology (Metric.distance (weightedMetricSequenceProduct M))
          (Metric.space (weightedMetricSequenceProduct M)) =
        productTopology (constantDiscreteFamily X (ω : V)) (ω : V) := by
    simpa [hSeqEq] using
      weightedMetricSequenceProduct_metricTopology_eq_productTopology
        (V := V) hM
  change Topology.mk (Metric.space (weightedMetricSequenceProduct M))
      (metricTopology (Metric.distance (weightedMetricSequenceProduct M))
        (Metric.space (weightedMetricSequenceProduct M))) =
    Topology.mk (productSpace (constantDiscreteFamily X (ω : V)) (ω : V))
      (productTopology (constantDiscreteFamily X (ω : V)) (ω : V))
  rw [hTopology, hSpace]

lemma constantDiscreteMetricFamily_weightedProduct_isCompleteMetricSpace (X : V) :
    IsCompleteMetricSpace
      (weightedMetricSequenceProduct (constantDiscreteMetricFamily X (ω : V))) := by
  let M : V := constantDiscreteMetricFamily X (ω : V)
  have hM : IsMetricSpaceSequence M := by
    dsimp [M]
    exact constantDiscreteMetricFamily_isMetricSpaceSequence (V := V) X
  exact weightedMetricSequenceProduct_isCompleteMetricSpace (V := V) hM (by
    intro i hi
    have hval : M ‘ i = discreteMetricSpace X := by
      dsimp [M]
      exact constantDiscreteMetricFamily_value X (ω : V) i hi
    rw [hval]
    exact discreteMetricSpace_isCompleteMetricSpace (V := V) X)

/-- The constant sequence of two-point discrete metric spaces. -/
noncomputable def cantorMetricFamily : V :=
  constantDiscreteMetricFamily (2 : V) (ω : V)

/-- Cantor space as a metric space, using the weighted product metric. -/
noncomputable def cantorMetricSpace : V :=
  weightedMetricSequenceProduct (cantorMetricFamily : V)

lemma cantorMetricFamily_isMetricSpaceSequence :
    IsMetricSpaceSequence (cantorMetricFamily : V) := by
  simpa [cantorMetricFamily] using
    constantDiscreteMetricFamily_isMetricSpaceSequence (V := V) (2 : V)

lemma cantorMetricSpace_isMetricSpace :
    IsMetricSpace (cantorMetricSpace : V) := by
  simpa [cantorMetricSpace, cantorMetricFamily] using
    weightedMetricSequenceProduct_isMetricSpace (V := V)
      (constantDiscreteMetricFamily_isMetricSpaceSequence (V := V) (2 : V))

lemma cantorMetricSpace_topologicalSpace_eq :
    Metric.topologicalSpace (cantorMetricSpace : V) = (cantorSpace : V) := by
  simpa [cantorMetricSpace, cantorMetricFamily, cantorSpace, cantorFamily] using
    constantDiscreteMetricFamily_weightedProduct_topologicalSpace_eq (V := V) (2 : V)

lemma cantorMetricSpace_isCompleteMetricSpace :
    IsCompleteMetricSpace (cantorMetricSpace : V) := by
  simpa [cantorMetricSpace, cantorMetricFamily] using
    constantDiscreteMetricFamily_weightedProduct_isCompleteMetricSpace
      (V := V) (2 : V)

/-- The constant sequence of countable discrete metric spaces. -/
noncomputable def baireMetricFamily : V :=
  constantDiscreteMetricFamily (ω : V) (ω : V)

/-- Baire space as a metric space, using the weighted product metric. -/
noncomputable def baireMetricSpace : V :=
  weightedMetricSequenceProduct (baireMetricFamily : V)

lemma baireMetricFamily_isMetricSpaceSequence :
    IsMetricSpaceSequence (baireMetricFamily : V) := by
  simpa [baireMetricFamily] using
    constantDiscreteMetricFamily_isMetricSpaceSequence (V := V) (ω : V)

lemma baireMetricSpace_isMetricSpace :
    IsMetricSpace (baireMetricSpace : V) := by
  simpa [baireMetricSpace, baireMetricFamily] using
    weightedMetricSequenceProduct_isMetricSpace (V := V)
      (constantDiscreteMetricFamily_isMetricSpaceSequence (V := V) (ω : V))

lemma baireMetricSpace_topologicalSpace_eq :
    Metric.topologicalSpace (baireMetricSpace : V) = (baireSpace : V) := by
  simpa [baireMetricSpace, baireMetricFamily, baireSpace, baireFamily] using
    constantDiscreteMetricFamily_weightedProduct_topologicalSpace_eq (V := V) (ω : V)

lemma baireMetricSpace_isCompleteMetricSpace :
    IsCompleteMetricSpace (baireMetricSpace : V) := by
  simpa [baireMetricSpace, baireMetricFamily] using
    constantDiscreteMetricFamily_weightedProduct_isCompleteMetricSpace
      (V := V) (ω : V)

lemma cantorMetricSpace_isPolishMetricSpace_of_separable
    (hsep : IsSeparable (cantorSpace : V)) :
    IsPolishMetricSpace (cantorMetricSpace : V) := by
  refine ⟨cantorMetricSpace_isCompleteMetricSpace (V := V), ?_⟩
  change IsSeparable (Metric.topologicalSpace (cantorMetricSpace : V))
  simpa [cantorMetricSpace_topologicalSpace_eq (V := V)] using hsep

lemma cantorMetricSpace_isPolishMetricSpace :
    IsPolishMetricSpace (cantorMetricSpace : V) := by
  exact cantorMetricSpace_isPolishMetricSpace_of_separable (V := V)
    (cantorSpace_isSeparable (V := V))

lemma cantorMetricSpace_isPolishMetricSpace_of_countable_dense_refinement {A e : V}
    (hA : A ⊆ (ω : V) ×ˢ (ω : V))
    (he : e ∈ Topology.space (cantorSpace : V) ^ A)
    (href : ∀ x : V, x ∈ Topology.space (cantorSpace : V) →
      ∀ U : V, U ∈ finiteIntersections (productSubbasis (cantorFamily : V) (ω : V))
          (Topology.space (cantorSpace : V)) →
        x ∈ U → ∃ p : V, p ∈ A ∧ e ‘ p ∈ U) :
    IsPolishMetricSpace (cantorMetricSpace : V) := by
  exact cantorMetricSpace_isPolishMetricSpace_of_separable (V := V) <|
    cantorSpace_isSeparable_of_countable_dense_refinement
      (V := V) hA he href

lemma baireMetricSpace_isPolishMetricSpace_of_separable
    (hsep : IsSeparable (baireSpace : V)) :
    IsPolishMetricSpace (baireMetricSpace : V) := by
  refine ⟨baireMetricSpace_isCompleteMetricSpace (V := V), ?_⟩
  change IsSeparable (Metric.topologicalSpace (baireMetricSpace : V))
  simpa [baireMetricSpace_topologicalSpace_eq (V := V)] using hsep

lemma baireMetricSpace_isPolishMetricSpace :
    IsPolishMetricSpace (baireMetricSpace : V) := by
  exact baireMetricSpace_isPolishMetricSpace_of_separable (V := V)
    (baireSpace_isSeparable (V := V))

lemma baireMetricSpace_isPolishMetricSpace_of_countable_dense_refinement {A e : V}
    (hA : A ⊆ (ω : V) ×ˢ (ω : V))
    (he : e ∈ Topology.space (baireSpace : V) ^ A)
    (href : ∀ x : V, x ∈ Topology.space (baireSpace : V) →
      ∀ U : V, U ∈ finiteIntersections (productSubbasis (baireFamily : V) (ω : V))
          (Topology.space (baireSpace : V)) →
        x ∈ U → ∃ p : V, p ∈ A ∧ e ‘ p ∈ U) :
    IsPolishMetricSpace (baireMetricSpace : V) := by
  exact baireMetricSpace_isPolishMetricSpace_of_separable (V := V) <|
    baireSpace_isSeparable_of_countable_dense_refinement
      (V := V) hA he href

lemma Metric.topologicalSpace_isTopologicalSpace {M : V} (h : IsMetricSpace M) :
    IsTopologicalSpace (Metric.topologicalSpace M) := by
  simpa [Metric.topologicalSpace] using
    metricTopologicalSpace_isTopologicalSpace (V := V) (d := Metric.distance M)
      (X := Metric.space M) h

lemma Metric.topologicalSpace_isHausdorff {M : V} (h : IsMetricSpace M) :
    IsHausdorff (Metric.topologicalSpace M) := by
  simpa [Metric.topologicalSpace] using
    metricTopologicalSpace_isHausdorff (V := V) (d := Metric.distance M)
      (X := Metric.space M) h

/-- The usual metric on the reals, encoded as a function graph:
`d(x,y) = |x + (-y)|`. -/
noncomputable def realDistance : V :=
  {p ∈ ((reals : V) ×ˢ (reals : V)) ×ˢ (reals : V) ;
    ∃ x : V, x ∈ (reals : V) ∧ ∃ y : V, y ∈ (reals : V) ∧
      p = ⟨⟨x, y⟩ₖ, realAbs (realAdd x (realNeg y))⟩ₖ}

@[simp] lemma mem_realDistance_iff {p : V} :
    p ∈ (realDistance : V) ↔
      ∃ x : V, x ∈ (reals : V) ∧ ∃ y : V, y ∈ (reals : V) ∧
        p = ⟨⟨x, y⟩ₖ, realAbs (realAdd x (realNeg y))⟩ₖ := by
  constructor
  · intro hp
    have hp' :
        p ∈ ((reals : V) ×ˢ (reals : V)) ×ˢ (reals : V) ∧
          ∃ x : V, x ∈ (reals : V) ∧ ∃ y : V, y ∈ (reals : V) ∧
            p = ⟨⟨x, y⟩ₖ, realAbs (realAdd x (realNeg y))⟩ₖ := by
      simpa [realDistance] using hp
    exact hp'.2
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
    have hdiff : realAdd x (realNeg y) ∈ (reals : V) :=
      realAdd_mem_reals (V := V) hx hnegy
    have hdist : realAbs (realAdd x (realNeg y)) ∈ (reals : V) :=
      realAbs_mem_reals (V := V) hdiff
    have hxy : ⟨x, y⟩ₖ ∈ (reals : V) ×ˢ (reals : V) := by
      simpa [kpair_mem_iff] using And.intro hx hy
    have hp :
        ⟨⟨x, y⟩ₖ, realAbs (realAdd x (realNeg y))⟩ₖ ∈
            ((reals : V) ×ˢ (reals : V)) ×ˢ (reals : V) ∧
          ∃ x' : V, x' ∈ (reals : V) ∧ ∃ y' : V, y' ∈ (reals : V) ∧
            ⟨⟨x, y⟩ₖ, realAbs (realAdd x (realNeg y))⟩ₖ =
              ⟨⟨x', y'⟩ₖ, realAbs (realAdd x' (realNeg y'))⟩ₖ := by
      refine ⟨?_, x, hx, y, hy, rfl⟩
      simpa [kpair_mem_iff] using And.intro hxy hdist
    simpa [realDistance] using hp

lemma realDistance_pair_mem {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    ⟨⟨x, y⟩ₖ, realAbs (realAdd x (realNeg y))⟩ₖ ∈ (realDistance : V) :=
  mem_realDistance_iff.mpr ⟨x, hx, y, hy, rfl⟩

lemma realDistance_mem_function :
    (realDistance : V) ∈ (reals : V) ^ ((reals : V) ×ˢ (reals : V)) := by
  refine mem_function.intro ?_ ?_
  · intro p hp
    have hp' :
        p ∈ ((reals : V) ×ˢ (reals : V)) ×ˢ (reals : V) ∧
          ∃ x : V, x ∈ (reals : V) ∧ ∃ y : V, y ∈ (reals : V) ∧
            p = ⟨⟨x, y⟩ₖ, realAbs (realAdd x (realNeg y))⟩ₖ := by
      simpa [realDistance] using hp
    exact hp'.1
  · intro p hp
    rcases mem_prod_iff.mp hp with ⟨x, hx, y, hy, rfl⟩
    refine ExistsUnique.intro (realAbs (realAdd x (realNeg y)))
      (realDistance_pair_mem (V := V) hx hy) ?_
    intro z hz
    rcases mem_realDistance_iff.mp hz with ⟨x', _hx', y', _hy', hpEq⟩
    rcases kpair_inj hpEq with ⟨hxyEq, hzEq⟩
    rcases kpair_inj hxyEq with ⟨hxEq, hyEq⟩
    simpa [hxEq.symm, hyEq.symm] using hzEq

lemma realDistance_value {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    (realDistance : V) ‘ ⟨x, y⟩ₖ = realAbs (realAdd x (realNeg y)) :=
  value_eq_of_kpair_mem (realDistance_mem_function (V := V))
    (realDistance_pair_mem (V := V) hx hy)

lemma realDistance_isMetricOn :
    IsMetricOn (realDistance : V) (reals : V) := by
  refine ⟨realDistance_mem_function (V := V), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [realDistance_value (V := V) hx hx, realAdd_right_neg (V := V) hx]
    exact realAbs_zero (V := V)
  · intro x hx y hy
    have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
    have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
    have hxy : realAdd x (realNeg y) ∈ (reals : V) :=
      realAdd_mem_reals (V := V) hx hnegy
    have hdiff_sym :
        realAdd y (realNeg x) = realNeg (realAdd x (realNeg y)) := by
      calc
        realAdd y (realNeg x) = realAdd (realNeg x) y := by
              rw [realAdd_comm (V := V) hy hnegx]
        _ = realAdd (realNeg x) (realNeg (realNeg y)) := by
              rw [realNeg_neg (V := V) hy]
        _ = realNeg (realAdd x (realNeg y)) := by
              rw [realNeg_add (V := V) hx hnegy]
    rw [realDistance_value (V := V) hx hy, realDistance_value (V := V) hy hx, hdiff_sym]
    exact (realAbs_neg (V := V) hxy).symm
  · intro x hx y hy hxyZero
    have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
    have hdiff : realAdd x (realNeg y) ∈ (reals : V) :=
      realAdd_mem_reals (V := V) hx hnegy
    have hAbsZero : realAbs (realAdd x (realNeg y)) = realZero := by
      simpa [realDistance_value (V := V) hx hy] using hxyZero
    have hdiffZero : realAdd x (realNeg y) = realZero :=
      realAbs_eq_zero (V := V) hdiff hAbsZero
    calc
      x = realAdd x realZero := by
            symm
            exact realAdd_zero_right (V := V) hx
      _ = realAdd x (realAdd (realNeg y) y) := by
            rw [realAdd_left_neg (V := V) hy]
      _ = realAdd (realAdd x (realNeg y)) y := by
            rw [← realAdd_assoc (V := V) hx hnegy hy]
      _ = realAdd realZero y := by
            rw [hdiffZero]
      _ = y := by
            rw [realAdd_zero_left (V := V) hy]
  · intro x hx y hy
    have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
    have hdiff : realAdd x (realNeg y) ∈ (reals : V) :=
      realAdd_mem_reals (V := V) hx hnegy
    rw [realDistance_value (V := V) hx hy]
    exact realAbs_nonneg (V := V) hdiff
  · intro x hx y hy z hz
    have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
    have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
    have hxy : realAdd x (realNeg y) ∈ (reals : V) :=
      realAdd_mem_reals (V := V) hx hnegy
    have hyz : realAdd y (realNeg z) ∈ (reals : V) :=
      realAdd_mem_reals (V := V) hy hnegz
    have hsum :
        realAdd (realAdd x (realNeg y)) (realAdd y (realNeg z)) =
          realAdd x (realNeg z) := by
      calc
        realAdd (realAdd x (realNeg y)) (realAdd y (realNeg z))
            = realAdd x (realAdd (realNeg y) (realAdd y (realNeg z))) := by
                rw [realAdd_assoc (V := V) hx hnegy hyz]
        _ = realAdd x (realAdd (realAdd (realNeg y) y) (realNeg z)) := by
                rw [← realAdd_assoc (V := V) hnegy hy hnegz]
        _ = realAdd x (realAdd realZero (realNeg z)) := by
                rw [realAdd_left_neg (V := V) hy]
        _ = realAdd x (realNeg z) := by
                rw [realAdd_zero_left (V := V) hnegz]
    have htri : realLE
        (realAbs (realAdd (realAdd x (realNeg y)) (realAdd y (realNeg z))))
        (realAdd (realAbs (realAdd x (realNeg y))) (realAbs (realAdd y (realNeg z)))) :=
      realAbs_add_le_add_abs (V := V) hxy hyz
    rw [realDistance_value (V := V) hx hz, realDistance_value (V := V) hx hy,
      realDistance_value (V := V) hy hz]
    simpa [hsum] using htri

/-- The real numbers as a metric space under the usual absolute-value distance. -/
noncomputable def realMetricSpace : V :=
  Metric.mk (reals : V) (realDistance : V)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.space_realMetricSpace :
    Metric.space (realMetricSpace : V) = (reals : V) := by
  simp [realMetricSpace]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma Metric.distance_realMetricSpace :
    Metric.distance (realMetricSpace : V) = (realDistance : V) := by
  simp [realMetricSpace]

lemma realMetricSpace_isMetricSpace :
    IsMetricSpace (realMetricSpace : V) := by
  simpa [realMetricSpace, IsMetricSpace] using realDistance_isMetricOn (V := V)

/-- The topology induced by the usual metric on the real numbers. -/
noncomputable def realMetricTopologicalSpace : V :=
  Metric.topologicalSpace (realMetricSpace : V)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma space_realMetricTopologicalSpace :
    Topology.space (realMetricTopologicalSpace : V) = (reals : V) := by
  simp [realMetricTopologicalSpace, Metric.topologicalSpace]

lemma realMetricTopologicalSpace_isTopologicalSpace :
    IsTopologicalSpace (realMetricTopologicalSpace : V) := by
  simpa [realMetricTopologicalSpace] using
    Metric.topologicalSpace_isTopologicalSpace (V := V)
      (M := realMetricSpace) (realMetricSpace_isMetricSpace (V := V))

/-- The canonical copy of the rationals as a subset of the real numbers. -/
noncomputable def realRationals : V :=
  {x ∈ (reals : V) ; ∃ q : V, q ∈ (rationals : V) ∧ x = realOfRational q}

@[definability] instance realRationals.definable :
    ℒₛₑₜ-predicate[V] (· = realRationals) := by
  change ℒₛₑₜ-predicate[V]
    (· = {x ∈ (reals : V) ;
      ∃ q : V, q ∈ (rationals : V) ∧ x = realOfRational q})
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realRationals_iff {x : V} :
    x ∈ (realRationals : V) ↔
      x ∈ (reals : V) ∧
        ∃ q : V, q ∈ (rationals : V) ∧ x = realOfRational q := by
  simp [realRationals]

lemma realOfRational_mem_realRationals {q : V} (hq : q ∈ (rationals : V)) :
    realOfRational q ∈ (realRationals : V) := by
  exact (mem_realRationals_iff (V := V)).2
    ⟨realOfRational_mem_reals (V := V) hq, q, hq, rfl⟩

lemma exists_realRational_mem_realDistance_ball {x ε : V}
    (hx : x ∈ (reals : V)) (hε : realLT realZero ε) :
    ∃ y ∈ (realRationals : V),
      y ∈ metricBall (realDistance : V) (reals : V) x ε := by
  let xε : V := realAdd x ε
  have hεReal : ε ∈ (reals : V) := hε.2.1
  have hxε : xε ∈ (reals : V) := by
    dsimp [xε]
    exact realAdd_mem_reals (V := V) hx hεReal
  have hx_lt_xε : realLT x xε := by
    have h := realLT_add_left (V := V) hx hε
    simpa [xε, realAdd_zero_right (V := V) hx] using h
  rcases exists_rational_between_reals (V := V) hx_lt_xε with
    ⟨q, hq, hxq, hqxε⟩
  let y : V := realOfRational q
  have hy : y ∈ (reals : V) := by
    dsimp [y]
    exact realOfRational_mem_reals (V := V) hq
  have hyRat : y ∈ (realRationals : V) := by
    dsimp [y]
    exact realOfRational_mem_realRationals (V := V) hq
  have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have hyxDiff : realAdd y (realNeg x) ∈ (reals : V) :=
    realAdd_mem_reals (V := V) hy hnegx
  have hdiff_sym :
      realAdd x (realNeg y) = realNeg (realAdd y (realNeg x)) := by
    calc
      realAdd x (realNeg y) = realAdd (realNeg y) x := by
            rw [realAdd_comm (V := V) hx hnegy]
      _ = realAdd (realNeg y) (realNeg (realNeg x)) := by
            rw [realNeg_neg (V := V) hx]
      _ = realNeg (realAdd y (realNeg x)) := by
            rw [realNeg_add (V := V) hy hnegx]
  have hdist_abs :
      realAbs (realAdd x (realNeg y)) = realAbs (realAdd y (realNeg x)) := by
    rw [hdiff_sym]
    exact realAbs_neg (V := V) hyxDiff
  have h0lt_yx : realLT realZero (realAdd y (realNeg x)) := by
    exact (realLT_iff_realZero_LT_add_neg (V := V) hx hy).1 (by
      simpa [y] using hxq)
  have habs_yx : realAbs (realAdd y (realNeg x)) = realAdd y (realNeg x) :=
    realAbs_eq_self_of_nonneg (V := V) (realLE_of_realLT (V := V) h0lt_yx)
  have hyx_lt_ε : realLT (realAdd y (realNeg x)) ε := by
    have hlt :
        realLT (realAdd y (realNeg x)) (realAdd xε (realNeg x)) :=
      realLT_add_right (V := V) (by simpa [y, xε] using hqxε) hnegx
    have hright_eq : realAdd xε (realNeg x) = ε := by
      calc
        realAdd xε (realNeg x)
            = realAdd (realAdd x ε) (realNeg x) := by rfl
        _ = realAdd (realAdd ε x) (realNeg x) := by
              rw [realAdd_comm (V := V) hx hεReal]
        _ = realAdd ε (realAdd x (realNeg x)) := by
              rw [realAdd_assoc (V := V) hεReal hx hnegx]
        _ = realAdd ε realZero := by
              rw [realAdd_right_neg (V := V) hx]
        _ = ε := by
              rw [realAdd_zero_right (V := V) hεReal]
    simpa [hright_eq] using hlt
  have hdist_lt_ε :
      realLT (realAbs (realAdd x (realNeg y))) ε := by
    rw [hdist_abs, habs_yx]
    exact hyx_lt_ε
  refine ⟨y, hyRat, ?_⟩
  exact (mem_metricBall_iff (d := (realDistance : V)) (X := (reals : V))
    (x := x) (ε := ε) (y := y)).2
    ⟨hy, by simpa [realDistance_value (V := V) hx hy] using hdist_lt_ε⟩

lemma realRationals_dense_realMetricTopologicalSpace :
    IsDense (realMetricTopologicalSpace : V) (realRationals : V) := by
  have hMetric : IsMetricOn (realDistance : V) (reals : V) :=
    realDistance_isMetricOn (V := V)
  have hBasis :
      IsBasisFor (metricTopologicalSpace (realDistance : V) (reals : V))
        (metricBasis (realDistance : V) (reals : V)) := by
    refine ⟨by simpa using hMetric.metricBasis_isBasis, ?_⟩
    simp [metricTopology]
  refine ⟨?_, ?_⟩
  · intro x hx
    simpa using (mem_realRationals_iff (V := V)).1 hx |>.1
  · intro x hxSpace U hU
    have hx : x ∈ (reals : V) := by
      simpa using hxSpace
    rcases hU with ⟨_hUSub, O, hOopen, hxO, hOU⟩
    have hOopen' :
        O ∈ Topology.topology
          (metricTopologicalSpace (realDistance : V) (reals : V)) := by
      simpa [realMetricTopologicalSpace, Metric.topologicalSpace] using hOopen
    rcases hBasis.exists_subset_of_open hOopen' hxO with
      ⟨B, hB, hxB, hBO⟩
    rcases (mem_metricBasis_iff (d := (realDistance : V)) (X := (reals : V))
        (U := B)).1 hB with
      ⟨_hBsub, a, ha, ε, hε, hBeq⟩
    have hxBall : x ∈ metricBall (realDistance : V) (reals : V) a ε := by
      simpa [hBeq] using hxB
    rcases (mem_metricBall_iff (d := (realDistance : V)) (X := (reals : V))
        (x := a) (ε := ε) (y := x)).1 hxBall with
      ⟨hxReals, hax⟩
    let margin : V := realAdd ε (realNeg ((realDistance : V) ‘ ⟨a, x⟩ₖ))
    have hdax : (realDistance : V) ‘ ⟨a, x⟩ₖ ∈ (reals : V) :=
      hMetric.value_mem_reals ha hxReals
    have hmarginPos : realLT realZero margin := by
      dsimp [margin]
      exact (realLT_iff_realZero_LT_add_neg (V := V) hdax hε.2.1).1 hax
    rcases exists_realRational_mem_realDistance_ball (V := V) hxReals hmarginPos with
      ⟨y, hyRat, hyBall⟩
    have hmarginLe :
        realLE margin (realAdd ε (realNeg ((realDistance : V) ‘ ⟨a, x⟩ₖ))) := by
      dsimp [margin]
      exact realLE_refl (V := V) hmarginPos.2.1
    have hyBallA : y ∈ metricBall (realDistance : V) (reals : V) a ε :=
      hMetric.metricBall_subset_of_radius_le_sub ha hxReals hax hmarginLe y hyBall
    have hyB : y ∈ B := by
      simpa [hBeq] using hyBallA
    exact ⟨y, mem_inter_iff.mpr ⟨hOU y (hBO y hyB), hyRat⟩⟩

lemma realRationals_cardLE_omega :
    (realRationals : V) ≤# (ω : V) := by
  let F : V → V := fun q ↦ realOfRational q
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] realOfRational
    infer_instance
  have hFmem : ∀ q ∈ (rationals : V), F q ∈ (reals : V) := by
    intro q hq
    dsimp [F]
    exact realOfRational_mem_reals (V := V) hq
  rcases graph_exists_mem_function_of_definableFunction
      (rationals : V) (reals : V) F hFdef hFmem with
    ⟨f, hfFun, hfGraph⟩
  have hRangeEq : range f = (realRationals : V) := by
    apply subset_antisymm
    · intro y hy
      rcases mem_range_iff.mp hy with ⟨q, hqy⟩
      have hq : q ∈ (rationals : V) := (mem_of_mem_functions hfFun hqy).1
      have hyEq : y = realOfRational q := by
        simpa [F] using (hfGraph q hq y).1 hqy
      rw [hyEq]
      exact realOfRational_mem_realRationals (V := V) hq
    · intro y hy
      rcases (mem_realRationals_iff (V := V)).1 hy with
        ⟨_hyReal, q, hq, hyEq⟩
      exact mem_range_iff.mpr ⟨q, (hfGraph q hq y).2 (by simpa [F] using hyEq)⟩
  have hRangeLeω : range f ≤# (ω : V) :=
    range_cardLE_omega_of_mem_function_of_cardLE_omega (V := V)
      (rationals_cardEQ_omega (V := V)).le hfFun
  simpa [hRangeEq] using hRangeLeω

lemma realMetricTopologicalSpace_isSeparable :
    IsSeparable (realMetricTopologicalSpace : V) := by
  exact ⟨realRationals, realRationals_cardLE_omega (V := V),
    realRationals_dense_realMetricTopologicalSpace (V := V)⟩

/-- Eventual lower bounds of a real-valued sequence. -/
noncomputable def eventualLowerBounds (s : V) : V :=
  {x ∈ (reals : V) ;
    ∃ N : V, N ∈ (ω : V) ∧
      ∀ n : V, n ∈ (ω : V) → N ⊆ n → realLE x (s ‘ n)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_eventualLowerBounds_iff {s x : V} :
    x ∈ eventualLowerBounds (V := V) s ↔
      x ∈ (reals : V) ∧
        ∃ N : V, N ∈ (ω : V) ∧
          ∀ n : V, n ∈ (ω : V) → N ⊆ n → realLE x (s ‘ n) := by
  simp [eventualLowerBounds]

lemma realCauchySequence_has_limit {s : V}
    (hs : IsCauchySequence (realDistance : V) (reals : V) s) :
    HasSequenceLimit (metricTopologicalSpace (realDistance : V) (reals : V)) s := by
  letI : ℒₛₑₜ-function₂[V] value := value.definable
  rcases hs.eventually_close (realZero_lt_realOne (V := V)) with
    ⟨N₀, hN₀ω, hN₀close⟩
  let a : V := s ‘ N₀
  have ha : a ∈ (reals : V) := by
    dsimp [a]
    exact hs.value_mem_space hN₀ω
  let lower₀ : V := realAdd a (realNeg (realOne : V))
  let upper₀ : V := realAdd a (realOne : V)
  have hlower₀ : lower₀ ∈ (reals : V) := by
    dsimp [lower₀]
    exact realAdd_mem_reals (V := V) ha
      (realNeg_mem_reals (V := V) (realOne_mem_reals (V := V)))
  have hupper₀ : upper₀ ∈ (reals : V) := by
    dsimp [upper₀]
    exact realAdd_mem_reals (V := V) ha (realOne_mem_reals (V := V))
  have hlower₀A : lower₀ ∈ eventualLowerBounds (V := V) s := by
    have htail :
        ∀ n : V, n ∈ (ω : V) → N₀ ⊆ n → realLE lower₀ (s ‘ n) := by
      intro n hnω hN₀n
      have hsn : s ‘ n ∈ (reals : V) := hs.value_mem_space hnω
      have hdist :
          realLT (realAbs (realAdd a (realNeg (s ‘ n)))) (realOne : V) := by
        have hclose := hN₀close N₀ hN₀ω (fun z hz ↦ hz) n hnω hN₀n
        simpa [a, realDistance_value (V := V) ha hsn] using hclose
      exact realAdd_neg_le_of_realAbs_add_neg_lt (V := V)
        ha hsn (realOne_mem_reals (V := V)) hdist
    exact (mem_eventualLowerBounds_iff (V := V)).2 ⟨hlower₀, N₀, hN₀ω, htail⟩
  have hAne : ∃ x : V, x ∈ eventualLowerBounds (V := V) s := ⟨lower₀, hlower₀A⟩
  have ha_le_upper₀ : realLE a upper₀ := by
    have h := realLE_add_left (V := V) ha
      (realLE_of_realLT (V := V) (realZero_lt_realOne (V := V)))
    simpa [upper₀, realAdd_zero_right (V := V) ha] using h
  have hupperBound : IsUpperBound (eventualLowerBounds (V := V) s) upper₀ := by
    refine ⟨hupper₀, ?_⟩
    intro x hxA
    rcases (mem_eventualLowerBounds_iff (V := V)).1 hxA with
      ⟨_hx, Nx, hNxω, hxTail⟩
    letI : IsOrdinal Nx := IsOrdinal.nat hNxω
    letI : IsOrdinal N₀ := IsOrdinal.nat hN₀ω
    rcases IsOrdinal.subset_or_supset (α := Nx) (β := N₀) with hNxN₀ | hN₀Nx
    · exact realLE_trans (V := V) (hxTail N₀ hN₀ω hNxN₀) ha_le_upper₀
    · have hNxVal : s ‘ Nx ∈ (reals : V) := hs.value_mem_space hNxω
      have hdist :
          realLT (realAbs (realAdd (s ‘ Nx) (realNeg a))) (realOne : V) := by
        have hclose := hN₀close Nx hNxω hN₀Nx N₀ hN₀ω (fun z hz ↦ hz)
        simpa [a, realDistance_value (V := V) hNxVal ha] using hclose
      have hNx_le_upper₀ : realLE (s ‘ Nx) upper₀ := by
        dsimp [upper₀]
        exact realLE_of_realAbs_add_neg_lt_right (V := V)
          hNxVal ha (realOne_mem_reals (V := V)) hdist
      exact realLE_trans (V := V) (hxTail Nx hNxω (fun z hz ↦ hz)) hNx_le_upper₀
  let L : V := ⋃ˢ eventualLowerBounds (V := V) s
  have hLUB : IsLeastUpperBound (eventualLowerBounds (V := V) s) L := by
    dsimp [L]
    exact sUnion_isLeastUpperBound_of_exists_mem_of_boundedAbove
      (V := V) hAne ⟨upper₀, hupperBound⟩
  have hL : L ∈ (reals : V) := hLUB.1.mem_reals
  refine ⟨L, ?_⟩
  refine isSequenceLimit_of_metric_tendsto
    (V := V) (d := (realDistance : V)) (X := (reals : V)) (s := s) (x := L)
    (realDistance_isMetricOn (V := V)) hs.sequence hL ?_
  intro ε hεPos
  let δ : V := realMul ε (realHalf : V)
  have hε : ε ∈ (reals : V) := hεPos.2.1
  have hδ : δ ∈ (reals : V) := by
    dsimp [δ]
    exact realMul_mem_reals (V := V) hε (realHalf_pos (V := V) |>.2.1)
  have hδPos : realLT realZero δ := by
    dsimp [δ]
    exact realMul_pos (V := V) hεPos (realHalf_pos (V := V))
  have hδltε : realLT δ ε := by
    dsimp [δ]
    exact realMul_half_lt_self (V := V) hεPos
  have hδ_add : realAdd δ δ = ε := by
    dsimp [δ]
    exact realMul_half_add_self (V := V) hε
  rcases hs.eventually_close hδPos with ⟨N, hNω, hNclose⟩
  refine ⟨N, hNω, ?_⟩
  intro n hnω hNn
  have hNVal : s ‘ N ∈ (reals : V) := hs.value_mem_space hNω
  have hnVal : s ‘ n ∈ (reals : V) := hs.value_mem_space hnω
  let lower : V := realAdd (s ‘ N) (realNeg δ)
  have hlower : lower ∈ (reals : V) := by
    dsimp [lower]
    exact realAdd_mem_reals (V := V) hNVal (realNeg_mem_reals (V := V) hδ)
  have hlowerA : lower ∈ eventualLowerBounds (V := V) s := by
    have htail :
        ∀ m : V, m ∈ (ω : V) → N ⊆ m → realLE lower (s ‘ m) := by
      intro m hmω hNm
      have hmVal : s ‘ m ∈ (reals : V) := hs.value_mem_space hmω
      have hdist :
          realLT (realAbs (realAdd (s ‘ N) (realNeg (s ‘ m)))) δ := by
        have hclose := hNclose N hNω (fun z hz ↦ hz) m hmω hNm
        simpa [realDistance_value (V := V) hNVal hmVal] using hclose
      exact realAdd_neg_le_of_realAbs_add_neg_lt (V := V)
        hNVal hmVal hδ hdist
    exact (mem_eventualLowerBounds_iff (V := V)).2 ⟨hlower, N, hNω, htail⟩
  have hlower_le_L : realLE lower L := hLUB.1.realLE hlowerA
  have hN_le_Lδ : realLE (s ‘ N) (realAdd L δ) := by
    have h := realLE_add_right (V := V) hlower_le_L hδ
    simpa [lower, realAdd_neg_add_right (V := V) hNVal hδ] using h
  let upper : V := realAdd (s ‘ n) δ
  have hupper : upper ∈ (reals : V) := by
    dsimp [upper]
    exact realAdd_mem_reals (V := V) hnVal hδ
  have hupperBound : IsUpperBound (eventualLowerBounds (V := V) s) upper := by
    refine ⟨hupper, ?_⟩
    intro y hyA
    rcases (mem_eventualLowerBounds_iff (V := V)).1 hyA with
      ⟨_hy, Ny, hNyω, hyTail⟩
    letI : IsOrdinal Ny := IsOrdinal.nat hNyω
    letI : IsOrdinal N := IsOrdinal.nat hNω
    rcases IsOrdinal.subset_or_supset (α := Ny) (β := N) with hNyN | hNNy
    · have hdist :
          realLT (realAbs (realAdd (s ‘ N) (realNeg (s ‘ n)))) δ := by
        have hclose := hNclose N hNω (fun z hz ↦ hz) n hnω hNn
        simpa [realDistance_value (V := V) hNVal hnVal] using hclose
      have hN_le_upper : realLE (s ‘ N) upper := by
        dsimp [upper]
        exact realLE_of_realAbs_add_neg_lt_right (V := V) hNVal hnVal hδ hdist
      exact realLE_trans (V := V) (hyTail N hNω hNyN) hN_le_upper
    · have hNyVal : s ‘ Ny ∈ (reals : V) := hs.value_mem_space hNyω
      have hdist :
          realLT (realAbs (realAdd (s ‘ Ny) (realNeg (s ‘ n)))) δ := by
        have hclose := hNclose Ny hNyω hNNy n hnω hNn
        simpa [realDistance_value (V := V) hNyVal hnVal] using hclose
      have hNy_le_upper : realLE (s ‘ Ny) upper := by
        dsimp [upper]
        exact realLE_of_realAbs_add_neg_lt_right (V := V) hNyVal hnVal hδ hdist
      exact realLE_trans (V := V) (hyTail Ny hNyω (fun z hz ↦ hz)) hNy_le_upper
  have hL_le_upper : realLE L upper := hLUB.2 upper hupperBound
  have hL_minus_sn_ltε : realLT (realAdd L (realNeg (s ‘ n))) ε := by
    have hnegSn : realNeg (s ‘ n) ∈ (reals : V) := realNeg_mem_reals (V := V) hnVal
    have h := realLE_add_right (V := V) hL_le_upper hnegSn
    have hLminus_le_δ : realLE (realAdd L (realNeg (s ‘ n))) δ := by
      simpa [upper, realAdd_add_left_neg (V := V) hnVal hδ] using h
    exact realLT_of_realLE_of_realLT (V := V) hLminus_le_δ hδltε
  have hsn_minus_L_ltε : realLT (realAdd (s ‘ n) (realNeg L)) ε := by
    have hdist :
        realLT (realAbs (realAdd (s ‘ n) (realNeg (s ‘ N)))) δ := by
      have hclose := hNclose n hnω hNn N hNω (fun z hz ↦ hz)
      simpa [realDistance_value (V := V) hnVal hNVal] using hclose
    have hn_lt_Nδ : realLT (s ‘ n) (realAdd (s ‘ N) δ) :=
      realLT_of_realAbs_add_neg_lt_right (V := V) hnVal hNVal hδ hdist
    have hNδ_le_Lε : realLE (realAdd (s ‘ N) δ) (realAdd L ε) := by
      have h := realLE_add_right (V := V) hN_le_Lδ hδ
      have hright : realAdd (realAdd L δ) δ = realAdd L ε := by
        rw [realAdd_assoc (V := V) hL hδ hδ]
        rw [hδ_add]
      simpa [hright] using h
    have hn_lt_Lε : realLT (s ‘ n) (realAdd L ε) :=
      realLT_of_realLT_of_realLE (V := V) hn_lt_Nδ hNδ_le_Lε
    have hnegL : realNeg L ∈ (reals : V) := realNeg_mem_reals (V := V) hL
    have h := realLT_add_right (V := V) hn_lt_Lε hnegL
    simpa [realAdd_add_left_neg (V := V) hL hε] using h
  have habs :
      realLT (realAbs (realAdd L (realNeg (s ‘ n)))) ε :=
    realAbs_add_neg_lt_of_bounds (V := V) hL hnVal hL_minus_sn_ltε hsn_minus_L_ltε
  simpa [realDistance_value (V := V) hL hnVal] using habs

lemma realDistance_isCompleteMetricOn :
    IsCompleteMetricOn (realDistance : V) (reals : V) := by
  refine ⟨realDistance_isMetricOn (V := V), ?_⟩
  intro s hs
  exact realCauchySequence_has_limit (V := V) hs

lemma realMetricSpace_isCompleteMetricSpace :
    IsCompleteMetricSpace (realMetricSpace : V) := by
  change IsCompleteMetricOn (Metric.distance (realMetricSpace : V))
    (Metric.space (realMetricSpace : V))
  rw [Metric.distance_realMetricSpace, Metric.space_realMetricSpace]
  exact realDistance_isCompleteMetricOn (V := V)

lemma realMetricSpace_isPolishMetricSpace :
    IsPolishMetricSpace (realMetricSpace : V) := by
  change IsPolishMetricOn (Metric.distance (realMetricSpace : V))
    (Metric.space (realMetricSpace : V))
  rw [Metric.distance_realMetricSpace, Metric.space_realMetricSpace]
  refine ⟨realDistance_isCompleteMetricOn (V := V), ?_⟩
  simpa [realMetricTopologicalSpace, Metric.topologicalSpace, realMetricSpace] using
    realMetricTopologicalSpace_isSeparable (V := V)

lemma closure_realRationals_realMetricTopologicalSpace :
    closure (realMetricTopologicalSpace : V) (realRationals : V) = (reals : V) := by
  have hDense := realRationals_dense_realMetricTopologicalSpace (V := V)
  have hClosed :=
    hDense.closure_eq_space (realMetricTopologicalSpace_isTopologicalSpace (V := V))
  simpa using hClosed

end Metric

end LO.FirstOrder.SetTheory
