module

public import Foundation.FirstOrder.SetTheory.LevyGodelPrimitiveGraphs
public import Foundation.FirstOrder.SetTheory.GodelClosedHulls
public import Foundation.FirstOrder.SetTheory.OmegaClassIteration
public import Foundation.FirstOrder.SetTheory.InternalGodelSeparation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsClosedUnderGodelOperations.binaryOperation {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (i : Fin 5)
    {a b : V} (ha : U a) (hb : U b) : U (godelBinaryOperation i a b) := by
  fin_cases i
  · exact hU.doubleton ha hb
  · exact hU.prod ha hb
  · exact hU.membershipRestriction ha hb
  · exact hU.diff ha hb
  · exact hU.inter ha hb

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsClosedUnderGodelOperations.unaryOperation {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (i : Fin 5)
    {a : V} (ha : U a) : U (godelUnaryOperation i a) := by
  fin_cases i
  · exact hU.sUnion ha
  · exact hU.domain ha
  · exact hU.inverse ha
  · exact hU.tripleCycle ha
  · exact hU.tripleSwap ha

def IsGodelBinaryOutput (z a b : V) : Prop :=
  ∃ i : Fin 5, z = godelBinaryOperation i a b

def IsGodelUnaryOutput (z a : V) : Prop :=
  ∃ i : Fin 5, z = godelUnaryOperation i a

instance IsGodelBinaryOutput.definable : ℒₛₑₜ-relation₃[V] IsGodelBinaryOutput :=
  Language.Definable.fintype_exs (fun i ↦ by
    change Language.Definable ℒₛₑₜ
      (fun v : Fin 3 → V ↦ v 0 = godelBinaryOperation i (v 1) (v 2))
    definability)

instance IsGodelUnaryOutput.definable : ℒₛₑₜ-relation[V] IsGodelUnaryOutput :=
  Language.Definable.fintype_exs (fun i ↦ by
    change Language.Definable ℒₛₑₜ
      (fun v : Fin 2 → V ↦ v 0 = godelUnaryOperation i (v 1))
    definability)

/-- One simultaneous closure step retains the entire previous stage
and adds every primitive result on every tuple of previous-stage inputs. -/
def IsGodelClosureStepMember (S z : V) : Prop :=
  z ∈ S ∨ (∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
    ∃ a ∈ S, IsGodelUnaryOutput z a

instance IsGodelClosureStepMember.definable :
    ℒₛₑₜ-relation[V] IsGodelClosureStepMember := by
  unfold IsGodelClosureStepMember
  definability

theorem existsUnique_godelClosureStep (S : V) :
    ∃! T : V, ∀ z, z ∈ T ↔ IsGodelClosureStepMember S z := by
  obtain ⟨M,hSM,_hTrans,hClosed⟩ := exists_transitive_godel_closed_hull S
  have hBound : ∀ z, IsGodelClosureStepMember S z → z ∈ M := by
    intro z hz
    rcases hz with hz | ⟨a,ha,b,hb,i,rfl⟩ | ⟨a,ha,i,rfl⟩
    · exact hSM z hz
    · exact hClosed.binaryOperation i (hSM a ha) (hSM b hb)
    · exact hClosed.unaryOperation i (hSM a ha)
  let T : V := {z ∈ M ; IsGodelClosureStepMember S z}
  have hT : ∀ z, z ∈ T ↔ IsGodelClosureStepMember S z := by
    intro z
    rw [mem_sep_iff]
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨hBound z h,h⟩⟩
  refine ⟨T,hT,?_⟩
  intro U hU
  exact mem_ext_iff.mpr (fun z ↦ (hU z).trans (hT z).symm)

/-- The unique simultaneous step is obtained by Separation inside a
previously proved operation-closed bounding set. Its value does not
depend on which bound proves set existence. -/
noncomputable def godelClosureStep (S : V) : V :=
  Classical.choose (existsUnique_godelClosureStep S)

theorem mem_godelClosureStep {S z : V} :
    z ∈ godelClosureStep S ↔ IsGodelClosureStepMember S z :=
  (Classical.choose_spec (existsUnique_godelClosureStep S)).1 z

instance godelClosureStep.definable : ℒₛₑₜ-function₁[V] godelClosureStep := by
  have hD : ℒₛₑₜ-relation[V]
      (fun T S ↦ ∀ z, z ∈ T ↔ IsGodelClosureStepMember S z) := by definability
  apply hD.of_iff
  intro v
  change v 0 = godelClosureStep (v 1) ↔ _
  constructor
  · intro h
    rw [h]
    exact fun z ↦ mem_godelClosureStep (S := v 1) (z := z)
  · intro h
    exact mem_ext_iff.mpr (fun z ↦ (h z).trans mem_godelClosureStep.symm)

theorem subset_godelClosureStep (S : V) : S ⊆ godelClosureStep S :=
  fun _ hz ↦ mem_godelClosureStep.mpr (Or.inl hz)

theorem godelBinaryOperation_mem_step {S a b : V}
    (i : Fin 5) (ha : a ∈ S) (hb : b ∈ S) :
    godelBinaryOperation i a b ∈ godelClosureStep S :=
  mem_godelClosureStep.mpr (Or.inr (Or.inl ⟨a,ha,b,hb,i,rfl⟩))

theorem godelUnaryOperation_mem_step {S a : V} (i : Fin 5) (ha : a ∈ S) :
    godelUnaryOperation i a ∈ godelClosureStep S :=
  mem_godelClosureStep.mpr (Or.inr (Or.inr ⟨a,ha,i,rfl⟩))

noncomputable def godelClosureStages (X : V) : V :=
  omegaClassIteration godelClosureStep godelClosureStep.definable X

instance godelClosureStages.definable : ℒₛₑₜ-function₁[V] godelClosureStages :=
  omegaClassIteration.definable godelClosureStep godelClosureStep.definable

theorem godelClosureStages_spec (X : V) :
    IsOmegaClassIteration godelClosureStep X (godelClosureStages X) :=
  omegaClassIteration_spec godelClosureStep godelClosureStep.definable X

noncomputable def godelClosureStage (X n : V) : V := (godelClosureStages X) ‘ n

instance godelClosureStage.definable : ℒₛₑₜ-function₂[V] godelClosureStage := by
  unfold godelClosureStage
  definability

@[simp] theorem godelClosureStage_zero (X : V) : godelClosureStage X 0 = X :=
  (godelClosureStages_spec X).2.2.1

theorem godelClosureStage_succ (X : V) {n : V} (hn : n ∈ (ω : V)) :
    godelClosureStage X (succ n) = godelClosureStep (godelClosureStage X n) :=
  (godelClosureStages_spec X).2.2.2 n hn

theorem godelClosureStage_subset_succ (X : V) {n : V} (hn : n ∈ (ω : V)) :
    godelClosureStage X n ⊆ godelClosureStage X (succ n) := by
  rw [godelClosureStage_succ X hn]
  exact subset_godelClosureStep _

theorem godelClosureStage_mono {X m n : V}
    (hn : n ∈ (ω : V)) (hmn : m ∈ n) :
    godelClosureStage X m ⊆ godelClosureStage X n := by
  have hAll : ∀ n ∈ (ω : V), ∀ m ∈ n,
      godelClosureStage X m ⊆ godelClosureStage X n := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ m ∈ n, godelClosureStage X m ⊆ godelClosureStage X n)
      (by definability)
    · intro m hm
      exact (not_mem_empty hm).elim
    · intro n hn ih m hm
      rcases mem_succ_iff.mp hm with rfl | hm
      · exact godelClosureStage_subset_succ X hn
      · exact subset_trans (ih m hm) (godelClosureStage_subset_succ X hn)
  exact hAll n hn m hmn

/-- The union of all whole native-omega stages, not the range of one
path applying one operation at a time. -/
noncomputable def godelClosure (X : V) : V := ⋃ˢ range (godelClosureStages X)

instance godelClosure.definable : ℒₛₑₜ-function₁[V] godelClosure := by
  unfold godelClosure
  definability

theorem mem_godelClosure {X z : V} :
    z ∈ godelClosure X ↔ ∃ n ∈ (ω : V), z ∈ godelClosureStage X n := by
  let f := godelClosureStages X
  have hSpec := godelClosureStages_spec X
  letI := hSpec.1
  have hf : f ∈ range f ^ (ω : V) := by
    rw [← hSpec.2.1]
    exact IsFunction.mem_function f
  constructor
  · intro hz
    obtain ⟨T,hT,hz⟩ := mem_sUnion_iff.mp hz
    obtain ⟨n,hnT⟩ := mem_range_iff.mp hT
    have hn : n ∈ (ω : V) := hSpec.2.1 ▸ mem_domain_of_kpair_mem hnT
    have hv : f ‘ n = T := value_eq_of_kpair_mem hf hnT
    refine ⟨n,hn,?_⟩
    change z ∈ value f n
    rw [hv]
    exact hz
  · rintro ⟨n,hn,hz⟩
    exact mem_sUnion_iff.mpr ⟨f ‘ n,value_mem_range hf hn,hz⟩

theorem godelClosureStage_subset {X n : V} (hn : n ∈ (ω : V)) :
    godelClosureStage X n ⊆ godelClosure X :=
  fun z hz ↦ (mem_godelClosure (X := X) (z := z)).mpr ⟨n,hn,hz⟩

theorem subset_godelClosure (X : V) : X ⊆ godelClosure X := by
  simpa using (godelClosureStage_subset (X := X) zero_mem_ω)

theorem exists_godelClosureStage_pair {X a b : V}
    (ha : a ∈ godelClosure X) (hb : b ∈ godelClosure X) :
    ∃ n ∈ (ω : V), a ∈ godelClosureStage X n ∧ b ∈ godelClosureStage X n := by
  obtain ⟨m,hm,ha⟩ := mem_godelClosure.mp ha
  obtain ⟨n,hn,hb⟩ := mem_godelClosure.mp hb
  letI := IsOrdinal.nat hm
  letI := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := m) (β := n) with hmn | rfl | hnm
  · exact ⟨n,hn,godelClosureStage_mono hn hmn a ha,hb⟩
  · exact ⟨m,hm,ha,hb⟩
  · exact ⟨m,hm,ha,godelClosureStage_mono hm hnm b hb⟩

theorem godelClosure_closed (X : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ godelClosure X) := by
  have hBinary (i : Fin 5) {a b : V} (ha : a ∈ godelClosure X) (hb : b ∈ godelClosure X) :
      godelBinaryOperation i a b ∈ godelClosure X := by
    obtain ⟨n,hn,ha,hb⟩ := exists_godelClosureStage_pair ha hb
    apply godelClosureStage_subset (ω_succ_closed hn)
    rw [godelClosureStage_succ X hn]
    exact godelBinaryOperation_mem_step i ha hb
  have hUnary (i : Fin 5) {a : V} (ha : a ∈ godelClosure X) :
      godelUnaryOperation i a ∈ godelClosure X := by
    obtain ⟨n,hn,ha⟩ := mem_godelClosure.mp ha
    apply godelClosureStage_subset (ω_succ_closed hn)
    rw [godelClosureStage_succ X hn]
    exact godelUnaryOperation_mem_step i ha
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b ha hb; exact hBinary 0 ha hb
  · intro a b ha hb; exact hBinary 1 ha hb
  · intro a b ha hb; exact hBinary 2 ha hb
  · intro a b ha hb; exact hBinary 3 ha hb
  · intro a b ha hb; exact hBinary 4 ha hb
  · intro a ha; exact hUnary 0 ha
  · intro a ha; exact hUnary 1 ha
  · intro a ha; exact hUnary 2 ha
  · intro a ha; exact hUnary 3 ha
  · intro a ha; exact hUnary 4 ha

/-- Minimality among definable closed classes uses native natural
induction, so nonstandard internal finite stages are covered as well. -/
theorem godelClosure_mem_definableClosedClass {U : V → Prop}
    (hDef : ℒₛₑₜ-predicate[V] U) (hU : IsClosedUnderGodelOperations U)
    {X : V} (hX : ∀ z ∈ X, U z) :
    ∀ z ∈ godelClosure X, U z := by
  letI := hDef
  have hAll : ∀ n ∈ (ω : V), ∀ z ∈ godelClosureStage X n, U z := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ z ∈ godelClosureStage X n, U z) (by definability)
    · simpa using hX
    · intro n hn ih z hz
      rw [godelClosureStage_succ X hn,mem_godelClosureStep] at hz
      rcases hz with hz | ⟨a,ha,b,hb,i,rfl⟩ | ⟨a,ha,i,rfl⟩
      · exact ih z hz
      · exact hU.binaryOperation i (ih a ha) (ih b hb)
      · exact hU.unaryOperation i (ih a ha)
  intro z hz
  obtain ⟨n,hn,hz⟩ := mem_godelClosure.mp hz
  exact hAll n hn z hz

theorem godelClosure_minimal {X T : V} (hXT : X ⊆ T)
    (hT : IsClosedUnderGodelOperations (fun z ↦ z ∈ T)) : godelClosure X ⊆ T :=
  godelClosure_mem_definableClosedClass (by definability) hT hXT

theorem godelClosure_mono {X Y : V} (hXY : X ⊆ Y) :
    godelClosure X ⊆ godelClosure Y :=
  godelClosure_minimal (subset_trans hXY (subset_godelClosure Y)) (godelClosure_closed Y)

/-- Every native expression with parameters from A belongs to the
global closure of A together with A as an additional input. This is
one direction only: no external-finiteness decoding is used. -/
theorem IsInternalGodelGenerated.mem_godelClosure {A B : V}
    (h : IsInternalGodelGenerated A B) : B ∈ godelClosure (A ∪ ({A} : V)) := by
  apply h.mem_definableClosedClass (by definability) (godelClosure_closed _)
  · exact subset_godelClosure _ _ (mem_union_iff.mpr (Or.inr (by simp)))
  · intro z hz
    exact subset_godelClosure _ _ (mem_union_iff.mpr (Or.inl hz))

theorem definablePowerSet_subset_godelClosure (A : V) :
    definablePowerSet A ⊆ godelClosure (A ∪ ({A} : V)) := by
  intro B hB
  exact (internallyGodelGenerated_of_mem_definablePowerSet hB).mem_godelClosure

end LO.FirstOrder.SetTheory
