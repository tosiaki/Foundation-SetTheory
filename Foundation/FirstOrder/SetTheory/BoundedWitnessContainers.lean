module

public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.MembershipBoundedFunctionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Replace a fixed existential block by witnesses in one named set.
The newly bound coordinates are in the same order as Matrix.appendr. -/
def boundedWitnessBlock {ξ : Type*} {n : ℕ} :
    (m : ℕ) → Semiterm ℒₛₑₜ ξ n →
      Semiformula ℒₛₑₜ ξ (n+m) → Semiformula ℒₛₑₜ ξ n
  | 0, _, φ => φ
  | m+1, B, φ => boundedWitnessBlock m B (membershipBex (boundedLiftTerm m B) φ)

theorem boundedWitnessBlock_membershipBounded {ξ : Type*} {n m : ℕ}
    (B : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n+m)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedWitnessBlock m B φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih => exact ih (.bex _ hφ)

section Evaluation
variable {V : Type*} [SetStructure V]

omit [SetStructure V] in
theorem boundedPrefixEnvironment_eq_appendr {m n : ℕ}
    (w : Fin m → V) (e : Fin n → V) :
    boundedPrefixEnvironment m w e = Matrix.appendr w e := by
  induction m with
  | zero => simp only [boundedPrefixEnvironment,Matrix.empty_eq,Matrix.appendr_nil]
  | succ m ih =>
    have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    calc
      boundedPrefixEnvironment (m+1) w e =
          w 0 :> Matrix.appendr (fun i : Fin m ↦ w i.succ) e := by
            rw [boundedPrefixEnvironment,ih]
      _ = Matrix.appendr (w 0 :> (fun i : Fin m ↦ w i.succ)) e := by
            rw [Matrix.appendr_cons]
      _ = Matrix.appendr w e := by rw [hSplit]

theorem eval_boundedWitnessBlock {ξ : Type*} {n m : ℕ}
    (B : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n+m))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedWitnessBlock m B φ) ↔
      ∃ w : Fin m → V, (∀ i, w i ∈ B.valm V e ε) ∧
        Semiformula.Evalm V (Matrix.appendr w e) ε φ := by
  induction m with
  | zero =>
    constructor
    · intro h
      exact ⟨![],fun i ↦ Fin.elim0 i,by simpa only [Matrix.appendr_nil] using h⟩
    · rintro ⟨w,_hw,h⟩
      simpa only [Matrix.empty_eq,Matrix.appendr_nil] using h
  | succ m ih =>
    rw [boundedWitnessBlock,ih]
    have hLift (w : Fin m → V) :
        (boundedLiftTerm m B).valm V (Matrix.appendr w e) ε = B.valm V e ε := by
      simpa only [boundedPrefixEnvironment_eq_appendr] using eval_boundedLiftTerm m w e ε B
    constructor
    · rintro ⟨w,hw,h⟩
      rw [eval_membershipBex,hLift] at h
      obtain ⟨x,hx,hφ⟩ := h
      exact ⟨x :> w,Fin.cases hx hw,by simpa only [Matrix.appendr_cons] using hφ⟩
    · rintro ⟨w,hw,hφ⟩
      refine ⟨(fun i ↦ w i.succ),(fun i ↦ hw i.succ),?_⟩
      rw [eval_membershipBex,hLift]
      refine ⟨w 0,hw 0,?_⟩
      have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [← Matrix.appendr_cons,hSplit]
      exact hφ
end Evaluation

section Containers
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The actual finite set of a fixed finite vector's values. Its entries
may be infinite sets; only the number of displayed witnesses is fixed. -/
noncomputable def finiteVectorSet : {m : ℕ} → (Fin m → V) → V
  | 0, _ => ∅
  | _+1, w => insert (w 0) (finiteVectorSet (fun i ↦ w i.succ))

theorem mem_finiteVectorSet {m : ℕ} (w : Fin m → V) (x : V) :
    x ∈ finiteVectorSet w ↔ ∃ i, x = w i := by
  induction m with
  | zero => simp [finiteVectorSet]
  | succ m ih =>
    rw [finiteVectorSet,mem_insert,ih]
    constructor
    · rintro (h | ⟨i,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      exact Fin.cases (fun h ↦ Or.inl h)
        (fun j h ↦ Or.inr ⟨j,h⟩) i h

theorem self_mem_finiteVectorSet {m : ℕ} (w : Fin m → V) (i : Fin m) :
    w i ∈ finiteVectorSet w :=
  (mem_finiteVectorSet w (w i)).mpr ⟨i,rfl⟩

/-- A fixed finite family is an actual member of a primitively closed
carrier, without requiring any collection of all finite families. -/
theorem IsClosedUnderGodelOperations.finiteVectorSet_mem {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hEmpty : U (∅ : V))
    {m : ℕ} (w : Fin m → V) (hw : ∀ i, U (w i)) : U (finiteVectorSet w) := by
  induction m with
  | zero => exact hEmpty
  | succ m ih => exact hU.insert (hw 0) (ih _ (fun i ↦ hw i.succ))

end Containers
end LO.FirstOrder.SetTheory
