module

public import Foundation.FirstOrder.SetTheory.SetMembershipIsoEvaluation
public import Foundation.FirstOrder.SetTheory.ConstructibleLimitOperations
public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages
public import Foundation.FirstOrder.SetTheory.LevyGodelClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- One fixed primitive-closure sentence. Its matrix is genuinely bounded. -/
def godelBinaryClosureSentence (i : Fin 5) : Sentence ℒₛₑₜ :=
  ∀⁰ (∀⁰ (∃⁰ (boundedGodelBinaryGraph i #0 #2 #1)))

def godelUnaryClosureSentence (i : Fin 5) : Sentence ℒₛₑₜ :=
  ∀⁰ (∃⁰ (boundedGodelUnaryGraph i #0 #1))

/-- A finite fixed sentence expressing empty-set existence and closure
under the ten rudimentary primitives. This is not a local ZF assertion. -/
def godelLocalClosureSentence : Sentence ℒₛₑₜ :=
  (∃⁰ boundedIsEmpty) ⋏
    (Matrix.conj godelBinaryClosureSentence ⋏ Matrix.conj godelUnaryClosureSentence)

variable {V : Type*} [SetStructure V]

private theorem evalInSet_closureConj {ξ : Type*} (M : V) (e : Fin n → V) (ε : ξ → V)
    (p : Fin k → Semiformula ℒₛₑₜ ξ n) :
    evalInSet M e ε (Matrix.conj p) ↔ ∀ i, evalInSet M e ε (p i) := by
  induction k with
  | zero => simp [Matrix.conj,evalInSet_verum_iff]
  | succ k ih =>
    simp only [Matrix.conj,evalInSet_and_iff,ih,Fin.forall_fin_succ,Matrix.vecTail,
      Function.comp_def]

variable [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem binaryGraph_local {M x y z : V} (hM : IsTransitive M)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (i : Fin 5) :
    evalInSet M ![z,y,x] Empty.elim (boundedGodelBinaryGraph i #0 #2 #1) ↔
      z = godelBinaryOperation i x y := by
  have hBound := (boundedGodelBinaryGraph_membershipBounded i
    (#0 : Semiterm ℒₛₑₜ Empty 3) #2 #1).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![z,y,x] Empty.elim
      (Fin.cases hz (Fin.cases hy (Fin.cases hx (fun j ↦ Fin.elim0 j))))
      (fun j ↦ nomatch j)
  exact hBound.trans (eval_boundedGodelBinaryGraph i #0 #2 #1 ![z,y,x] Empty.elim)

private theorem unaryGraph_local {M x z : V} (hM : IsTransitive M)
    (hx : x ∈ M) (hz : z ∈ M) (i : Fin 5) :
    evalInSet M ![z,x] Empty.elim (boundedGodelUnaryGraph i #0 #1) ↔
      z = godelUnaryOperation i x := by
  have hBound := (boundedGodelUnaryGraph_membershipBounded i
    (#0 : Semiterm ℒₛₑₜ Empty 2) #1).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![z,x] Empty.elim
      (Fin.cases hz (Fin.cases hx (fun j ↦ Fin.elim0 j))) (fun j ↦ nomatch j)
  exact hBound.trans (eval_boundedGodelUnaryGraph i #0 #1 ![z,x] Empty.elim)

/-- For a transitive carrier, the fixed binary sentence means actual
ambient closure. Only the ambient Zermelo axioms are used. -/
theorem evalInSet_godelBinaryClosureSentence {M : V} (hM : IsTransitive M) (i : Fin 5) :
    setModelsSentence M (godelBinaryClosureSentence i) ↔
      ∀ x ∈ M, ∀ y ∈ M, godelBinaryOperation i x y ∈ M := by
  have hRaw : setModelsSentence M (godelBinaryClosureSentence i) ↔
      ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M,
        evalInSet M ![z,y,x] Empty.elim (boundedGodelBinaryGraph i #0 #2 #1) := by
    simp only [setModelsSentence,godelBinaryClosureSentence,evalInSet_all_iff,evalInSet_exs_iff]
  rw [hRaw]
  constructor
  · intro h x hx y hy
    obtain ⟨z,hz,hGraph⟩ := h x hx y hy
    exact (binaryGraph_local hM hx hy hz i).mp hGraph ▸ hz
  · intro h x hx y hy
    have hz := h x hx y hy
    exact ⟨_,hz,(binaryGraph_local hM hx hy hz i).mpr rfl⟩

theorem evalInSet_godelUnaryClosureSentence {M : V} (hM : IsTransitive M) (i : Fin 5) :
    setModelsSentence M (godelUnaryClosureSentence i) ↔
      ∀ x ∈ M, godelUnaryOperation i x ∈ M := by
  have hRaw : setModelsSentence M (godelUnaryClosureSentence i) ↔
      ∀ x ∈ M, ∃ z ∈ M,
        evalInSet M ![z,x] Empty.elim (boundedGodelUnaryGraph i #0 #1) := by
    simp only [setModelsSentence,godelUnaryClosureSentence,evalInSet_all_iff,evalInSet_exs_iff]
  rw [hRaw]
  constructor
  · intro h x hx
    obtain ⟨z,hz,hGraph⟩ := h x hx
    exact (unaryGraph_local hM hx hz i).mp hGraph ▸ hz
  · intro h x hx
    have hz := h x hx
    exact ⟨_,hz,(unaryGraph_local hM hx hz i).mpr rfl⟩

/-- Exact local meaning of the finite rudimentary-closure sentence.
The transitive carrier need not itself satisfy any axioms of set theory. -/
theorem evalInSet_godelLocalClosureSentence {M : V} (hM : IsTransitive M) :
    setModelsSentence M godelLocalClosureSentence ↔
      (∅ : V) ∈ M ∧ IsClosedUnderGodelOperations (fun x ↦ x ∈ M) := by
  have hEmpty : evalInSet M ![] Empty.elim (∃⁰ boundedIsEmpty) ↔ (∅ : V) ∈ M := by
    rw [evalInSet_exs_iff]
    constructor
    · rintro ⟨z,hz,hGraph⟩
      have hAbs := boundedIsEmpty_membershipBounded.evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) ![z] Empty.elim
        (Fin.cases hz (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j)
      have he : z = (∅ : V) := isEmpty_iff_eq_empty.mp
        ((eval_boundedIsEmpty_iff ![z]).mp (hAbs.mp hGraph))
      exact he ▸ hz
    · intro hEmpty
      refine ⟨∅,hEmpty,?_⟩
      apply boundedIsEmpty_membershipBounded.evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) ![∅] Empty.elim
        (Fin.cases hEmpty (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j) |>.mpr
      exact (eval_boundedIsEmpty_iff ![∅]).mpr (isEmpty_iff_eq_empty.mpr rfl)
  have hRaw : setModelsSentence M godelLocalClosureSentence ↔
      (∅ : V) ∈ M ∧
        (∀ i : Fin 5, ∀ x ∈ M, ∀ y ∈ M, godelBinaryOperation i x y ∈ M) ∧
        (∀ i : Fin 5, ∀ x ∈ M, godelUnaryOperation i x ∈ M) := by
    simp only [setModelsSentence,godelLocalClosureSentence,evalInSet_and_iff,
      evalInSet_closureConj,hEmpty]
    exact and_congr Iff.rfl (and_congr
      (forall_congr' (evalInSet_godelBinaryClosureSentence hM))
      (forall_congr' (evalInSet_godelUnaryClosureSentence hM)))
  rw [hRaw]
  constructor
  · rintro ⟨he,hb,hu⟩
    have hBinary (i : Fin 5) {x y : V} (hx : x ∈ M) (hy : y ∈ M) := hb i x hx y hy
    have hUnary (i : Fin 5) {x : V} (hx : x ∈ M) := hu i x hx
    exact ⟨he,⟨hBinary 0,hBinary 1,hBinary 2,hBinary 3,hBinary 4,
      hUnary 0,hUnary 1,hUnary 2,hUnary 3,hUnary 4⟩⟩
  · rintro ⟨he,hClosed⟩
    exact ⟨he,fun i _ hx _ hy ↦ hClosed.binaryOperation i hx hy,
      fun i _ hx ↦ hClosed.unaryOperation i hx⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Finite fixed-formula transport gives rudimentary closure of an
elementary collapse without asserting that either carrier models ZF. -/
theorem IsInternalSetElementarySubset.collapse_godelClosed {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A)) :
    (∅ : V) ∈ setMembershipCollapse X ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ setMembershipCollapse X) :=
  (evalInSet_godelLocalClosureSentence (setMembershipCollapse_isTransitive X)).mp
    ((hX.collapse_setModelsSentence_iff hA godelLocalClosureSentence).mp
      ((evalInSet_godelLocalClosureSentence hA).mpr ⟨hEmpty,hClosed⟩))

theorem setModels_godelLocalClosureSentence_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    setModelsSentence (constructibleHierarchy δ) godelLocalClosureSentence := by
  apply (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mpr
  refine ⟨?_,constructibleHierarchy_limit_godelClosed hδ⟩
  have hZero : (0 : V) ∈ δ := hδ.omega_subset 0 zero_mem_ω
  simpa only [zero_def] using
    (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr hZero

theorem IsInternalSetElementarySubset.collapse_godelClosed_of_constructibleHierarchy_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) :
    (∅ : V) ∈ setMembershipCollapse X ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ setMembershipCollapse X) :=
  (evalInSet_godelLocalClosureSentence (setMembershipCollapse_isTransitive X)).mp
    ((hX.collapse_setModelsSentence_iff (constructibleHierarchy_isTransitive hδ.1)
      godelLocalClosureSentence).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ))

theorem IsInternalSetElementarySubset.collapse_hf_subset {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A)) :
    cumulativeHierarchy (ω : V) ⊆ setMembershipCollapse X := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed hA hEmpty hClosed
  exact hc.hf_subset he

theorem IsInternalSetElementarySubset.collapse_finite_subset_mem {X A s : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A))
    (hs : IsFinite s) (hSub : s ⊆ setMembershipCollapse X) : s ∈ setMembershipCollapse X := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed hA hEmpty hClosed
  exact hc.finite_subset_mem he hs hSub

theorem IsInternalSetElementarySubset.collapse_hf_subset_of_constructibleHierarchy_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) : cumulativeHierarchy (ω : V) ⊆ setMembershipCollapse X := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact hc.hf_subset he

theorem IsInternalSetElementarySubset.collapse_finite_subset_mem_of_constructibleHierarchy_limit
    {X δ s : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (hs : IsFinite s) (hSub : s ⊆ setMembershipCollapse X) :
    s ∈ setMembershipCollapse X := by
  obtain ⟨he,hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact hc.finite_subset_mem he hs hSub

end LO.FirstOrder.SetTheory
