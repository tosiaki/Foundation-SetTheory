module

public import Foundation.FirstOrder.SetTheory.GodelMembershipTupleExpressions
public import Foundation.FirstOrder.SetTheory.MembershipBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A single finite expression works for every tuple box. Its output has
no junk tuples, and membership on tuples is exactly the given predicate.
Unused coordinates and empty carriers are permitted. -/
def IsGodelTupleRepresentable {n : ℕ} (P : (Fin (n + 1) → V) → Prop) : Prop :=
  ∃ E : GodelExpr (Fin (n + 1)), ∀ A : Fin (n + 1) → V,
    E.eval A ⊆ godelTupleProduct A ∧
      ∀ e, (∀ i, e i ∈ A i) → (godelTupleCode e ∈ E.eval A ↔ P e)

namespace IsGodelTupleRepresentable
variable {n : ℕ} {P Q : (Fin (n + 1) → V) → Prop}

theorem congr (hP : IsGodelTupleRepresentable P) (h : ∀ e, P e ↔ Q e) :
    IsGodelTupleRepresentable Q := by
  obtain ⟨E,hE⟩ := hP
  exact ⟨E,fun A ↦ ⟨(hE A).1,fun e he ↦ ((hE A).2 e he).trans (h e)⟩⟩

theorem truth : IsGodelTupleRepresentable (fun _ : Fin (n + 1) → V ↦ True) := by
  refine ⟨GodelExpr.tupleProduct GodelExpr.var,?_⟩
  intro A
  simp only [GodelExpr.eval_tupleProduct,GodelExpr.eval]
  exact ⟨subset_refl _,fun e he ↦ iff_of_true
    ((godelTupleCode_mem_godelTupleProduct_iff A e).mpr he) trivial⟩

theorem neg (hP : IsGodelTupleRepresentable P) :
    IsGodelTupleRepresentable (fun e ↦ ¬P e) := by
  obtain ⟨E,hE⟩ := hP
  refine ⟨.diff (GodelExpr.tupleProduct GodelExpr.var) E,?_⟩
  intro A
  simp only [GodelExpr.eval,GodelExpr.eval_tupleProduct]
  refine ⟨fun z hz ↦ (mem_sdiff_iff.mp hz).1,?_⟩
  intro e he
  rw [mem_sdiff_iff,(hE A).2 e he]
  exact and_iff_right ((godelTupleCode_mem_godelTupleProduct_iff A e).mpr he)

theorem falsity : IsGodelTupleRepresentable (fun _ : Fin (n + 1) → V ↦ False) :=
  (truth (V := V) (n := n)).neg.congr (fun _ ↦ not_true)

theorem and (hP : IsGodelTupleRepresentable P) (hQ : IsGodelTupleRepresentable Q) :
    IsGodelTupleRepresentable (fun e ↦ P e ∧ Q e) := by
  obtain ⟨E,hE⟩ := hP
  obtain ⟨F,hF⟩ := hQ
  refine ⟨.inter E F,?_⟩
  intro A
  change E.eval A ∩ F.eval A ⊆ _ ∧ _
  refine ⟨fun z hz ↦ (hE A).1 z (mem_inter_iff.mp hz).1,?_⟩
  intro e he
  change godelTupleCode e ∈ E.eval A ∩ F.eval A ↔ _
  rw [mem_inter_iff,(hE A).2 e he,(hF A).2 e he]

theorem or (hP : IsGodelTupleRepresentable P) (hQ : IsGodelTupleRepresentable Q) :
    IsGodelTupleRepresentable (fun e ↦ P e ∨ Q e) := by
  obtain ⟨E,hE⟩ := hP
  obtain ⟨F,hF⟩ := hQ
  refine ⟨E.binaryUnion F,?_⟩
  intro A
  rw [GodelExpr.eval_binaryUnion]
  refine ⟨?_,?_⟩
  · intro z hz
    exact (mem_union_iff.mp hz).elim ((hE A).1 z) ((hF A).1 z)
  · intro e he
    rw [mem_union_iff,(hE A).2 e he,(hF A).2 e he]

theorem membership (i j : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e : Fin (n + 1) → V ↦ e i ∈ e j) := by
  by_cases hij : i = j
  · subst j
    exact (falsity (V := V) (n := n)).congr (fun e ↦
      iff_of_false id (mem_irrefl (e i)))
  · exact exists_godelMembershipTupleExpr i j hij

/-- A new witness ranges over the union of its bounding coordinate's
carrier. Intersecting with the membership relation enforces its actual
bound, and domain removes precisely this last tuple coordinate. -/
theorem boundedExists {P : (Fin (n + 2) → V) → Prop}
    (hP : IsGodelTupleRepresentable P) (i : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e ↦ ∃ x ∈ e i, P (x :> e)) := by
  obtain ⟨E,hE⟩ := hP
  obtain ⟨M,hM⟩ := membership (V := V) (n := n + 1) 0 i.succ
  let σ : Fin (n + 2) → GodelExpr (Fin (n + 1)) :=
    Fin.cases (.sUnion (.var i)) GodelExpr.var
  let R : GodelExpr (Fin (n + 1)) := .inter (E.subst σ) (M.subst σ)
  have hEval (A : Fin (n + 1) → V) :
      R.eval A = E.eval ((⋃ˢ (A i)) :> A) ∩ M.eval ((⋃ˢ (A i)) :> A) := by
    have hσ : (fun j ↦ (σ j).eval A) = ((⋃ˢ (A i)) :> A) := by
      funext j
      exact Fin.cases rfl (fun _ ↦ rfl) j
    simp only [R,GodelExpr.eval,GodelExpr.eval_subst,hσ]
  refine ⟨.domain R,?_⟩
  intro A
  change domain (R.eval A) ⊆ _ ∧ _
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨w,hw⟩ := mem_domain_iff.mp hz
    rw [hEval] at hw
    have hBox := (hE ((⋃ˢ (A i)) :> A)).1 _ (mem_inter_iff.mp hw).1
    change ⟨z,w⟩ₖ ∈ godelTupleProduct A ×ˢ (⋃ˢ (A i)) at hBox
    exact (kpair_mem_iff.mp hBox).1
  · intro e he
    change godelTupleCode e ∈ domain (R.eval A) ↔ _
    rw [mem_domain_iff]
    constructor
    · rintro ⟨w,hw⟩
      rw [hEval] at hw
      obtain ⟨hwE,hwM⟩ := mem_inter_iff.mp hw
      have hBox := (hE ((⋃ˢ (A i)) :> A)).1 _ hwE
      change ⟨godelTupleCode e,w⟩ₖ ∈ godelTupleProduct A ×ˢ (⋃ˢ (A i)) at hBox
      have hwC := (kpair_mem_iff.mp hBox).2
      have he' : ∀ j, (w :> e) j ∈ ((⋃ˢ (A i)) :> A) j := Fin.cases hwC he
      exact ⟨w,((hM _).2 (w :> e) he').mp hwM,
        ((hE _).2 (w :> e) he').mp hwE⟩
    · rintro ⟨w,hwi,hwP⟩
      have hwC : w ∈ ⋃ˢ (A i) := mem_sUnion_iff.mpr ⟨e i,he i,hwi⟩
      have he' : ∀ j, (w :> e) j ∈ ((⋃ˢ (A i)) :> A) j := Fin.cases hwC he
      refine ⟨w,?_⟩
      rw [hEval]
      exact mem_inter_iff.mpr ⟨((hE _).2 (w :> e) he').mpr hwP,
        ((hM _).2 (w :> e) he').mpr hwi⟩

theorem boundedForall {P : (Fin (n + 2) → V) → Prop}
    (hP : IsGodelTupleRepresentable P) (i : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e ↦ ∀ x ∈ e i, P (x :> e)) :=
  (hP.neg.boundedExists i).neg.congr (fun _ ↦ by simp)

/-- Extensional equality is obtained from two bounded counterexample
relations. This also covers repeated coordinates uniformly. -/
theorem equality (i j : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e : Fin (n + 1) → V ↦ e i = e j) := by
  have h₁ := (membership (V := V) (n := n + 1) 0 j.succ).neg.boundedExists i
  have h₂ := (membership (V := V) (n := n + 1) 0 i.succ).neg.boundedExists j
  apply (h₁.neg.and h₂.neg).congr
  intro e
  change ((¬∃ z ∈ e i, z ∉ e j) ∧ (¬∃ z ∈ e j, z ∉ e i)) ↔ e i = e j
  constructor
  · rintro ⟨h₁,h₂⟩
    apply subset_antisymm
    · intro z hz
      by_contra h
      exact h₁ ⟨z,hz,h⟩
    · intro z hz
      by_contra h
      exact h₂ ⟨z,hz,h⟩
  · intro h
    rw [h]
    exact ⟨fun ⟨z,hz,hnz⟩ ↦ hnz hz,fun ⟨z,hz,hnz⟩ ↦ hnz hz⟩

end IsGodelTupleRepresentable

end LO.FirstOrder.SetTheory
