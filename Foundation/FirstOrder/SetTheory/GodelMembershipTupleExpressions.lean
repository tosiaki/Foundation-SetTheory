module

public import Foundation.FirstOrder.SetTheory.GodelTupleAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private def dropSecond (n : ℕ) : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private theorem prod_extend_spec {n : ℕ} (E : GodelExpr (Fin (n + 1)))
    (hE : ∀ A : Fin (n + 1) → V, E.eval A ⊆ godelTupleProduct A)
    (A : Fin (n + 2) → V) :
    (.prod (E.rename Fin.succ) (.var 0) : GodelExpr (Fin (n + 2))).eval A ⊆ godelTupleProduct A ∧
      ∀ e : Fin (n + 2) → V, (∀ i, e i ∈ A i) →
        (godelTupleCode e ∈ (GodelExpr.prod (E.rename Fin.succ) (.var 0)).eval A ↔
          godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ) ∈
            E.eval (fun i : Fin (n + 1) ↦ A i.succ)) := by
  constructor
  · intro p hp
    change p ∈ (E.rename Fin.succ).eval A ×ˢ A 0 at hp
    rw [GodelExpr.eval_rename] at hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hE _ _ hx,hy⟩
  · intro e he
    change ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ),e 0⟩ₖ ∈
      (E.rename Fin.succ).eval A ×ˢ A 0 ↔ _
    rw [GodelExpr.eval_rename,kpair_mem_iff]
    exact and_iff_left (he 0)

private theorem insertSecond_spec {n : ℕ} (E : GodelExpr (Fin (n + 2)))
    (hE : ∀ A : Fin (n + 2) → V, E.eval A ⊆ godelTupleProduct A)
    (A : Fin (n + 3) → V) :
    (.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1)) :
      GodelExpr (Fin (n + 3))).eval A ⊆ godelTupleProduct A ∧
      ∀ e : Fin (n + 3) → V, (∀ i, e i ∈ A i) →
        (godelTupleCode e ∈ (GodelExpr.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1))).eval A ↔
          godelTupleCode (e ∘ dropSecond n) ∈ E.eval (A ∘ dropSecond n)) := by
  let B : Fin (n + 2) → V := A 0 :> (fun i : Fin (n + 1) ↦ A i.succ.succ)
  have hA : A ∘ dropSecond n = B := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hRename : (E.rename (dropSecond n)).eval A = E.eval B := by
    rw [GodelExpr.eval_rename,hA]
  have hSmall : E.eval B ⊆ godelTupleProduct
      (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ A 0 := by
    have h := hE B
    rw [show B = A 0 :> (fun i : Fin (n + 1) ↦ A i.succ.succ) from rfl,
      godelTupleProduct_cons] at h
    exact h
  have hBound : (E.rename (dropSecond n)).eval A ×ˢ A 1 ⊆
      (godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ A 0) ×ˢ A 1 := by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hp
    rw [hRename] at hx
    exact kpair_mem_iff.mpr ⟨hSmall _ hx,hy⟩
  constructor
  · change tripleSwap ((E.rename (dropSecond n)).eval A ×ˢ A 1) ⊆ _
    have h := tripleSwap_mono hBound
    rw [tripleSwap_prod] at h
    exact h
  · intro e he
    change ⟨⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ),e 1⟩ₖ,e 0⟩ₖ ∈
      tripleSwap ((E.rename (dropSecond n)).eval A ×ˢ A 1) ↔ _
    rw [ktriple_mem_tripleSwap_iff,kpair_mem_iff,GodelExpr.eval_rename]
    have hCode : godelTupleCode (e ∘ dropSecond n) =
        ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ),e 0⟩ₖ := rfl
    rw [hCode]
    exact and_iff_left (he 1)

/-- Every distinct-coordinate membership test has a genuine finite
expression in the ten operations. The expression is uniform in all
carriers. Its value contains only well-formed tuples from their box. -/
theorem exists_godelMembershipTupleExpr {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ A : Fin (n + 1) → V,
      E.eval A ⊆ godelTupleProduct A ∧
        ∀ e : Fin (n + 1) → V, (∀ k, e k ∈ A k) →
          (godelTupleCode e ∈ E.eval A ↔ e i ∈ e j) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) i
    have hj : j = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) j
    exact (hij (hi.trans hj.symm)).elim
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j =>
        cases n with
        | zero =>
          have hj : j = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) j
          subst j
          exact ⟨adjacentMembershipTupleExpr 0 true,fun A ↦ adjacentMembershipTupleExpr_spec 0 true A⟩
        | succ n =>
          cases j using Fin.cases with
          | zero =>
            exact ⟨adjacentMembershipTupleExpr (n + 1) true,
              fun A ↦ adjacentMembershipTupleExpr_spec (n + 1) true A⟩
          | succ j =>
            obtain ⟨E,hE⟩ := ih 0 j.succ (by intro h; have hv := congrArg Fin.val h; simp at hv)
            refine ⟨.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1)),?_⟩
            intro A
            obtain ⟨hSub,hMem⟩ := insertSecond_spec E (fun B ↦ (hE B).1) A
            refine ⟨hSub,fun e he ↦ (hMem e he).trans ?_⟩
            exact (hE (A ∘ dropSecond n)).2 (e ∘ dropSecond n) (fun k ↦ he _)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        cases n with
        | zero =>
          have hi : i = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) i
          subst i
          exact ⟨adjacentMembershipTupleExpr 0 false,fun A ↦ adjacentMembershipTupleExpr_spec 0 false A⟩
        | succ n =>
          cases i using Fin.cases with
          | zero =>
            exact ⟨adjacentMembershipTupleExpr (n + 1) false,
              fun A ↦ adjacentMembershipTupleExpr_spec (n + 1) false A⟩
          | succ i =>
            obtain ⟨E,hE⟩ := ih i.succ 0 (by intro h; have hv := congrArg Fin.val h; simp at hv)
            refine ⟨.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1)),?_⟩
            intro A
            obtain ⟨hSub,hMem⟩ := insertSecond_spec E (fun B ↦ (hE B).1) A
            refine ⟨hSub,fun e he ↦ (hMem e he).trans ?_⟩
            exact (hE (A ∘ dropSecond n)).2 (e ∘ dropSecond n) (fun k ↦ he _)
      | succ j =>
        obtain ⟨E,hE⟩ := ih i j (fun h ↦ hij (congrArg Fin.succ h))
        refine ⟨.prod (E.rename Fin.succ) (.var 0),?_⟩
        intro A
        obtain ⟨hSub,hMem⟩ := prod_extend_spec E (fun B ↦ (hE B).1) A
        refine ⟨hSub,fun e he ↦ (hMem e he).trans ?_⟩
        exact (hE (fun k ↦ A k.succ)).2 (fun k ↦ e k.succ) (fun k ↦ he k.succ)

end LO.FirstOrder.SetTheory
