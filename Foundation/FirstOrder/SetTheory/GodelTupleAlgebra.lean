module

public import Foundation.FirstOrder.SetTheory.GodelExpression

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Reverse left-nested tuple coding. The first assignment coordinate is
the outer right component, so adjoining a new bound variable makes domain
the corresponding existential projection. A one-coordinate tuple is the
coordinate itself; no zero-argument constant is needed. -/
noncomputable def godelTupleCode : {n : ℕ} → (Fin (n + 1) → V) → V
  | 0, e => e 0
  | n + 1, e => ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ),e 0⟩ₖ

@[simp] theorem godelTupleCode_one (e : Fin 1 → V) : godelTupleCode e = e 0 := rfl

@[simp] theorem godelTupleCode_cons {n : ℕ} (x : V) (e : Fin (n + 1) → V) :
    godelTupleCode (x :> e) = ⟨godelTupleCode e,x⟩ₖ := rfl

theorem godelTupleCode_injective {n : ℕ} :
    Function.Injective (godelTupleCode (V := V) (n := n)) := by
  induction n with
  | zero =>
    intro e f h
    funext i
    have hi : i = 0 := Fin.cases rfl (fun j ↦ Fin.elim0 j) i
    simpa only [hi,godelTupleCode] using h
  | succ n ih =>
    intro e f h
    have hp := kpair_inj h
    have ht := ih hp.1
    funext i
    exact Fin.cases hp.2 (fun j ↦ congrFun ht j) i

/-- The box of reverse tuple codes, formed using products alone. -/
noncomputable def godelTupleProduct : {n : ℕ} → (Fin (n + 1) → V) → V
  | 0, A => A 0
  | n + 1, A => godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ) ×ˢ A 0

@[simp] theorem godelTupleProduct_one (A : Fin 1 → V) :
    godelTupleProduct A = A 0 := rfl

@[simp] theorem godelTupleProduct_cons {n : ℕ} (X : V) (A : Fin (n + 1) → V) :
    godelTupleProduct (X :> A) = godelTupleProduct A ×ˢ X := rfl

theorem mem_godelTupleProduct_iff {n : ℕ} {A : Fin (n + 1) → V} {z : V} :
    z ∈ godelTupleProduct A ↔
      ∃ e : Fin (n + 1) → V, (∀ i, e i ∈ A i) ∧ z = godelTupleCode e := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro hz
      exact ⟨![z],Fin.cases hz (fun j ↦ Fin.elim0 j),rfl⟩
    · rintro ⟨e,he,rfl⟩
      exact he 0
  | succ n ih =>
    change z ∈ godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ) ×ˢ A 0 ↔ _
    rw [mem_prod_iff]
    constructor
    · rintro ⟨p,hp,x,hx,rfl⟩
      obtain ⟨e,he,rfl⟩ := ih.mp hp
      exact ⟨x :> e,Fin.cases hx he,rfl⟩
    · rintro ⟨e,he,rfl⟩
      exact ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ),
        ih.mpr ⟨_,fun i ↦ he i.succ,rfl⟩,e 0,he 0,rfl⟩

@[simp] theorem godelTupleCode_mem_godelTupleProduct_iff {n : ℕ}
    (A e : Fin (n + 1) → V) :
    godelTupleCode e ∈ godelTupleProduct A ↔ ∀ i, e i ∈ A i := by
  rw [mem_godelTupleProduct_iff]
  constructor
  · rintro ⟨f,hf,hEq⟩
    have h := godelTupleCode_injective hEq
    subst f
    exact hf
  · intro he
    exact ⟨e,he,rfl⟩

namespace GodelExpr

/-- A genuine finite expression for the tuple box, with arbitrary
expressions as its carriers. -/
def tupleProduct {ι : Type*} : {n : ℕ} → (Fin (n + 1) → GodelExpr ι) → GodelExpr ι
  | 0, A => A 0
  | n + 1, A => .prod (tupleProduct (fun i : Fin (n + 1) ↦ A i.succ)) (A 0)

@[simp] theorem eval_tupleProduct {ι : Type*} {n : ℕ}
    (A : Fin (n + 1) → GodelExpr ι) (v : ι → V) :
    (tupleProduct A).eval v = godelTupleProduct (fun i ↦ (A i).eval v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x ↦ x ×ˢ (A 0).eval v) (ih _)

end GodelExpr

private theorem tupleReassociate_subset {P Q A B : V} (hQ : Q ⊆ A ×ˢ B) :
    tripleCycle (inverse (P ×ˢ Q)) ⊆ (P ×ˢ A) ×ˢ B := by
  intro p hp
  obtain ⟨x,y,z,h,rfl⟩ := mem_tripleCycle_iff.mp hp
  have hProd := kpair_mem_iff.mp (kpair_mem_inverse_iff.mp h)
  have hxy := kpair_mem_iff.mp (hQ _ hProd.2)
  exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hProd.1,hxy.1⟩,hxy.2⟩

/-- The membership test on the two outermost coordinates, in either
orientation, with all remaining coordinates retained. -/
def adjacentMembershipTupleExpr : (n : ℕ) → Bool → GodelExpr (Fin (n + 2))
  | 0, forward => if forward then
      .inverse (.membershipRestriction (.var 0) (.var 1))
      else .membershipRestriction (.var 1) (.var 0)
  | n + 1, forward => .tripleCycle (.inverse (.prod
      (.tupleProduct (fun i : Fin (n + 1) ↦ .var i.succ.succ))
      (if forward then .inverse (.membershipRestriction (.var 0) (.var 1))
        else .membershipRestriction (.var 1) (.var 0))))

theorem adjacentMembershipTupleExpr_spec (n : ℕ) (forward : Bool)
    (A : Fin (n + 2) → V) :
    (adjacentMembershipTupleExpr n forward).eval A ⊆ godelTupleProduct A ∧
      ∀ e : Fin (n + 2) → V, (∀ i, e i ∈ A i) →
        (godelTupleCode e ∈ (adjacentMembershipTupleExpr n forward).eval A ↔
          if forward then e 0 ∈ e 1 else e 1 ∈ e 0) := by
  have hQ : ∀ {X Y : V}, inverse (membershipRestriction X Y) ⊆ Y ×ˢ X := by
    intro X Y p hp
    obtain ⟨x,y,h,rfl⟩ := mem_inverse_iff.mp hp
    have hxy := kpair_mem_iff.mp (membershipRestriction_subset_prod X Y _ h)
    exact kpair_mem_iff.mpr ⟨hxy.2,hxy.1⟩
  cases n with
  | zero =>
    cases forward <;>
      simp only [adjacentMembershipTupleExpr,GodelExpr.eval,godelTupleProduct,
        Bool.false_eq_true,ite_false,ite_true] <;> constructor
    · exact membershipRestriction_subset_prod _ _
    · intro e he
      change ⟨e 1,e 0⟩ₖ ∈ membershipRestriction (A 1) (A 0) ↔ e 1 ∈ e 0
      simp only [kpair_mem_membershipRestriction_iff,he 1,he 0,true_and]
    · exact hQ
    · intro e he
      change ⟨e 1,e 0⟩ₖ ∈ inverse (membershipRestriction (A 0) (A 1)) ↔ e 0 ∈ e 1
      simp only [kpair_mem_inverse_iff,kpair_mem_membershipRestriction_iff,he 0,he 1,true_and]
  | succ n =>
    cases forward <;>
      simp only [adjacentMembershipTupleExpr,GodelExpr.eval,GodelExpr.eval_tupleProduct,
        godelTupleProduct,Bool.false_eq_true,ite_false,ite_true] <;> constructor
    · exact tupleReassociate_subset (membershipRestriction_subset_prod _ _)
    · intro e he
      change ⟨⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ),e 1⟩ₖ,e 0⟩ₖ ∈
        tripleCycle (inverse (godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ
          membershipRestriction (A 1) (A 0))) ↔ e 1 ∈ e 0
      simp only [ktriple_mem_tripleCycle_iff,kpair_mem_inverse_iff,kpair_mem_iff,
        godelTupleCode_mem_godelTupleProduct_iff,kpair_mem_membershipRestriction_iff,
        he 0,he 1,true_and]
      exact and_iff_right (fun i ↦ he i.succ.succ)
    · exact tupleReassociate_subset hQ
    · intro e he
      change ⟨⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ),e 1⟩ₖ,e 0⟩ₖ ∈
        tripleCycle (inverse (godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ
          inverse (membershipRestriction (A 0) (A 1)))) ↔ e 0 ∈ e 1
      simp only [ktriple_mem_tripleCycle_iff,kpair_mem_inverse_iff,kpair_mem_iff,
        godelTupleCode_mem_godelTupleProduct_iff,kpair_mem_membershipRestriction_iff,
        he 0,he 1,true_and]
      exact and_iff_right (fun i ↦ he i.succ.succ)

end LO.FirstOrder.SetTheory
