module

public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.GodelExpressionBoundedness
public import Foundation.FirstOrder.SetTheory.LevyGodelPrimitiveGraphs
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A fixed externally finite number of successor stages. This notation
does not assert an externally finite bound on native expression depths. -/
noncomputable def constructibleStageAdvance (α : V) : ℕ → V
  | 0 => α
  | k + 1 => succ (constructibleStageAdvance α k)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem constructibleStageAdvance_zero (α : V) :
    constructibleStageAdvance α 0 = α := rfl

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem constructibleStageAdvance_succ (α : V) (k : ℕ) :
    constructibleStageAdvance α (k + 1) = succ (constructibleStageAdvance α k) := rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem constructibleStageAdvance_isOrdinal {α : V} (hα : IsOrdinal α) (k : ℕ) :
    IsOrdinal (constructibleStageAdvance α k) := by
  induction k with
  | zero => exact hα
  | succ k ih => exact ih.succ

theorem constructibleHierarchy_advance_mono {α : V} (hα : IsOrdinal α)
    {k l : ℕ} (hkl : k ≤ l) :
    constructibleHierarchy (constructibleStageAdvance α k) ⊆
      constructibleHierarchy (constructibleStageAdvance α l) := by
  induction l, hkl using Nat.le_induction with
  | base => exact subset_refl _
  | succ l _hl ih =>
      exact subset_trans ih
        (constructibleHierarchy_subset_succ (constructibleStageAdvance_isOrdinal hα l))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem constructibleStageAdvance_mem_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (k : ℕ) :
    constructibleStageAdvance α k ∈ δ := by
  induction k with
  | zero => exact hαδ
  | succ k ih => exact hδ.succ_mem ih

/-- A bounded operation presentation defines its output over any
transitive carrier containing the parameters and every output element.
This uses only fixed-formula bounded absoluteness and native Def admission. -/
theorem MembershipBoundedOperationPresentation.mem_definablePowerSet_of_subset
    {k : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedOperationPresentation Empty F) {M : V}
    (hM : IsTransitive M) (e : Fin k → V) (he : ∀ i, e i ∈ M)
    (hSub : F e ⊆ M) : F e ∈ definablePowerSet M := by
  let t : Fin k → Semiterm ℒₛₑₜ Empty (k + 1) := fun i ↦ .bvar i.succ
  let φ := C.mem (#0 : Semiterm ℒₛₑₜ Empty (k + 1)) t
  have hφ : IsMembershipBounded φ := C.mem_bounded #0 t
  apply mem_definablePowerSet_of_evalInSet φ e he hSub
  intro x hx
  rw [hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    (x :> e) Empty.elim
    (Fin.cases hx (fun i ↦ he i)) (fun i ↦ Empty.elim i)]
  exact (C.eval_mem #0 t (x :> e) Empty.elim).symm

theorem MembershipBoundedOperationPresentation.mem_constructibleHierarchy_succ
    {k : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedOperationPresentation Empty F) {α : V}
    (hα : IsOrdinal α) (e : Fin k → V)
    (he : ∀ i, e i ∈ constructibleHierarchy α)
    (hSub : F e ⊆ constructibleHierarchy α) :
    F e ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact C.mem_definablePowerSet_of_subset (constructibleHierarchy_isTransitive hα) e he hSub

theorem doubleton_mem_constructibleHierarchy_succ {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    doubleton x y ∈ constructibleHierarchy (succ α) := by
  apply (godelDoubletonPresentation (V := V) Empty).mem_constructibleHierarchy_succ
    hα ![x,y] (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))
  intro z hz
  exact (mem_doubleton_iff.mp hz).elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)

/-- Kuratowski pairing costs two successor stages, uniformly in its inputs. -/
theorem kpair_mem_constructibleHierarchy_advance_two {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    (⟨x,y⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 2) := by
  have hSingleton : ({x} : V) ∈ constructibleHierarchy (succ α) :=
    doubleton_mem_constructibleHierarchy_succ hα hx hx
  have hDoubleton := doubleton_mem_constructibleHierarchy_succ hα hx hy
  simpa only [constructibleStageAdvance,SetTheory.kpair,pair_eq_doubleton] using
    doubleton_mem_constructibleHierarchy_succ hα.succ hSingleton hDoubleton

/-- A left-nested triple costs four successor stages. -/
theorem ktriple_mem_constructibleHierarchy_advance_four {α x y z : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) (hz : z ∈ constructibleHierarchy α) :
    (⟨⟨x,y⟩ₖ,z⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 4) := by
  have hPair := kpair_mem_constructibleHierarchy_advance_two hα hx hy
  have hz' := constructibleHierarchy_advance_mono hα (show 0 ≤ 2 by decide) z hz
  simpa only [constructibleStageAdvance] using
    kpair_mem_constructibleHierarchy_advance_two
      (constructibleStageAdvance_isOrdinal hα 2) hPair hz'

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem coordinates_mem_transitive {M x y : V} (hM : IsTransitive M)
    (hPair : (⟨x,y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hDoubleton : doubleton x y ∈ M :=
    hM.transitive _ hPair _ (by simp [SetTheory.kpair,← pair_eq_doubleton])
  exact ⟨hM.transitive _ hDoubleton _ (by simp),
    hM.transitive _ hDoubleton _ (by simp)⟩

private noncomputable def binaryPresentation (i : Fin 5) :
    MembershipBoundedOperationPresentation (V := V) Empty
      (fun e : Fin 2 → V ↦ godelBinaryOperation i (e 0) (e 1)) := by
  exact Fin.cases (godelDoubletonPresentation Empty)
    (Fin.cases (godelProdPresentation Empty)
      (Fin.cases (godelMembershipRestrictionPresentation Empty)
        (Fin.cases (godelDiffPresentation Empty)
          (Fin.cases (godelInterPresentation Empty) (fun j ↦ Fin.elim0 j))))) i

private noncomputable def unaryPresentation (i : Fin 5) :
    MembershipBoundedOperationPresentation (V := V) Empty
      (fun e : Fin 1 → V ↦ godelUnaryOperation i (e 0)) := by
  exact Fin.cases (godelSUnionPresentation Empty)
    (Fin.cases (godelDomainPresentation Empty)
      (Fin.cases (godelInversePresentation Empty)
        (Fin.cases (godelTripleCyclePresentation Empty)
          (Fin.cases (godelTripleSwapPresentation Empty) (fun j ↦ Fin.elim0 j))))) i

private theorem binary_subset_four (i : Fin 5) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    godelBinaryOperation i x y ⊆ constructibleHierarchy (constructibleStageAdvance α 4) := by
  have hTrans := constructibleHierarchy_isTransitive hα
  have hUp := constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide)
  have hPair {a b : V} (ha : a ∈ x) (hb : b ∈ y) :
      (⟨a,b⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 4) :=
    constructibleHierarchy_advance_mono hα (show 2 ≤ 4 by decide) _
      (kpair_mem_constructibleHierarchy_advance_two hα
        (hTrans.transitive _ hx _ ha) (hTrans.transitive _ hy _ hb))
  fin_cases i
  · intro z hz
    exact (mem_doubleton_iff.mp hz).elim (fun h ↦ h ▸ hUp _ hx) (fun h ↦ h ▸ hUp _ hy)
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hz
    exact hPair ha hb
  · intro z hz
    obtain ⟨a,ha,b,hb,_hab,rfl⟩ := mem_membershipRestriction_iff.mp hz
    exact hPair ha hb
  · intro z hz
    exact hUp z (hTrans.transitive _ hx z (mem_sdiff_iff.mp hz).1)
  · intro z hz
    exact hUp z (hTrans.transitive _ hx z (mem_inter_iff.mp hz).1)

private theorem unary_subset_four (i : Fin 5) {α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α) :
    godelUnaryOperation i x ⊆ constructibleHierarchy (constructibleStageAdvance α 4) := by
  have hTrans := constructibleHierarchy_isTransitive hα
  have hUp := constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide)
  have hRow {a b : V} (h : (⟨a,b⟩ₖ : V) ∈ x) :
      a ∈ constructibleHierarchy α ∧ b ∈ constructibleHierarchy α :=
    coordinates_mem_transitive hTrans (hTrans.transitive _ hx _ h)
  have hTriple {a b c : V} (h : (⟨⟨a,b⟩ₖ,c⟩ₖ : V) ∈ x) :
      a ∈ constructibleHierarchy α ∧ b ∈ constructibleHierarchy α ∧
        c ∈ constructibleHierarchy α := by
    have hOuter := hRow h
    have hInner := coordinates_mem_transitive hTrans hOuter.1
    exact ⟨hInner.1,hInner.2,hOuter.2⟩
  fin_cases i
  · intro z hz
    obtain ⟨w,hw,hz⟩ := mem_sUnion_iff.mp hz
    exact hUp z (hTrans.transitive _ (hTrans.transitive _ hx _ hw) _ hz)
  · intro z hz
    obtain ⟨b,h⟩ := mem_domain_iff.mp hz
    exact hUp z (hRow h).1
  · intro z hz
    obtain ⟨a,b,h,rfl⟩ := mem_inverse_iff.mp hz
    exact constructibleHierarchy_advance_mono hα (show 2 ≤ 4 by decide) _
      (kpair_mem_constructibleHierarchy_advance_two hα (hRow h).2 (hRow h).1)
  · intro z hz
    obtain ⟨a,b,c,h,rfl⟩ := mem_tripleCycle_iff.mp hz
    exact ktriple_mem_constructibleHierarchy_advance_four hα
      (hTriple h).2.2 (hTriple h).1 (hTriple h).2.1
  · intro z hz
    obtain ⟨a,b,c,h,rfl⟩ := mem_tripleSwap_iff.mp hz
    exact ktriple_mem_constructibleHierarchy_advance_four hα
      (hTriple h).1 (hTriple h).2.2 (hTriple h).2.1

/-- Every binary primitive has a fixed five-successor bound on L stages. -/
theorem godelBinaryOperation_mem_constructibleHierarchy_advance (i : Fin 5) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    godelBinaryOperation i x y ∈
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  apply (binaryPresentation i).mem_constructibleHierarchy_succ
    (constructibleStageAdvance_isOrdinal hα 4) ![x,y]
  · exact Fin.cases (constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _ hx)
      (Fin.cases (constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _ hy)
        (fun j ↦ Fin.elim0 j))
  · exact binary_subset_four i hα hx hy

/-- Every unary primitive has the same fixed five-successor bound. -/
theorem godelUnaryOperation_mem_constructibleHierarchy_advance (i : Fin 5) {α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α) :
    godelUnaryOperation i x ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
  apply (unaryPresentation i).mem_constructibleHierarchy_succ
    (constructibleStageAdvance_isOrdinal hα 4) ![x]
  · exact Fin.cases (constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _ hx)
      (fun j ↦ Fin.elim0 j)
  · exact unary_subset_four i hα hx

private theorem common_limit_stage {δ x y : V} (hδ : IsLimitOrdinal δ)
    (hx : x ∈ constructibleHierarchy δ) (hy : y ∈ constructibleHierarchy δ) :
    ∃ α ∈ δ, x ∈ constructibleHierarchy α ∧ y ∈ constructibleHierarchy α := by
  obtain ⟨α,hαδ,hx⟩ := (mem_constructibleHierarchy_limit hδ).mp hx
  obtain ⟨β,hβδ,hy⟩ := (mem_constructibleHierarchy_limit hδ).mp hy
  letI := hδ.1.of_mem hαδ
  letI := hδ.1.of_mem hβδ
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · exact ⟨β,hβδ,constructibleHierarchy_mono inferInstance inferInstance h _ hx,hy⟩
  · exact ⟨α,hαδ,hx,constructibleHierarchy_mono inferInstance inferInstance h _ hy⟩

/-- Every limit L stage is closed under the ten primitives, choice-free.
No local ZF model assumption or collection of an entire omega-hull is used. -/
theorem constructibleHierarchy_limit_godelClosed {δ : V} (hδ : IsLimitOrdinal δ) :
    IsClosedUnderGodelOperations (fun x ↦ x ∈ constructibleHierarchy δ) := by
  have hBinary (i : Fin 5) {x y : V} (hx : x ∈ constructibleHierarchy δ)
      (hy : y ∈ constructibleHierarchy δ) :
      godelBinaryOperation i x y ∈ constructibleHierarchy δ := by
    obtain ⟨α,hαδ,hx,hy⟩ := common_limit_stage hδ hx hy
    exact (mem_constructibleHierarchy_limit hδ).mpr
      ⟨constructibleStageAdvance α 5,constructibleStageAdvance_mem_limit hδ hαδ 5,
        godelBinaryOperation_mem_constructibleHierarchy_advance i (hδ.1.of_mem hαδ) hx hy⟩
  have hUnary (i : Fin 5) {x : V} (hx : x ∈ constructibleHierarchy δ) :
      godelUnaryOperation i x ∈ constructibleHierarchy δ := by
    obtain ⟨α,hαδ,hx⟩ := (mem_constructibleHierarchy_limit hδ).mp hx
    exact (mem_constructibleHierarchy_limit hδ).mpr
      ⟨constructibleStageAdvance α 5,constructibleStageAdvance_mem_limit hδ hαδ 5,
        godelUnaryOperation_mem_constructibleHierarchy_advance i (hδ.1.of_mem hαδ) hx⟩
  exact ⟨hBinary 0,hBinary 1,hBinary 2,hBinary 3,hBinary 4,
    hUnary 0,hUnary 1,hUnary 2,hUnary 3,hUnary 4⟩

end LO.FirstOrder.SetTheory

