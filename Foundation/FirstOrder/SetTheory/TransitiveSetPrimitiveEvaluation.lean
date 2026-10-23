module

public import Foundation.FirstOrder.SetTheory.TransitiveSetOperations
public import Foundation.FirstOrder.SetTheory.InternalEvaluationQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
variable {U : Set V}

/-- The actual doubleton graph is absolute on a transitive induced class,
without assuming that the class is a model of set theory. -/
theorem eval_doubleton_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 3 → U) :
    U ⊧/e doubleton.dfn ↔ (e 0).val = doubleton (e 1).val (e 2).val := by
  have hEval : U ⊧/e doubleton.dfn ↔
      ∀ z : U, z ∈ e 0 ↔ z = e 1 ∨ z = e 2 := by simp [doubleton.dfn]
  rw [hEval]
  constructor
  · intro h
    apply transitiveSubtype_val_eq_of_mem_iff hU
    · intro z hz
      rcases mem_doubleton_iff.mp hz with rfl | rfl
      · exact (e 1).property
      · exact (e 2).property
    · intro z
      simpa only [mem_doubleton_iff, Subtype.ext_iff] using h z
  · intro h z
    change z.val ∈ (e 0).val ↔ _
    rw [h]
    simp only [mem_doubleton_iff, Subtype.ext_iff]

theorem eval_singleton_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    U ⊧/e singleton.dfn ↔ (e 0).val = ({(e 1).val} : V) := by
  simp [singleton.dfn, eval_doubleton_subtype_iff hU, singleton_def]

/-- The existing unbounded successor graph is absolute by transitivity,
not by incorrectly declaring its literal syntax membership-bounded. -/
theorem eval_isSucc_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    U ⊧/e isSucc ↔ (e 0).val = succ (e 1).val := by
  have hEval : U ⊧/e isSucc ↔ ∀ z : U, z ∈ e 0 ↔ z = e 1 ∨ z ∈ e 1 := by
    simp [isSucc]
  rw [hEval]
  constructor
  · intro h
    apply transitiveSubtype_val_eq_of_mem_iff hU
    · intro z hz
      rcases mem_succ_iff.mp hz with rfl | hz
      · exact (e 1).property
      · exact hU _ (e 1).property z hz
    · intro z
      simpa only [mem_succ_iff, Subtype.ext_iff] using h z
  · intro h z
    change z.val ∈ (e 0).val ↔ _
    rw [h]
    simp only [mem_succ_iff, Subtype.ext_iff, submodel_mem_iff]

/-- The literal ordered-pair graph uses universal graph calls. Closure
under doubletons supplies their witnesses, preventing vacuous truth in
a transitive class that lacks those intermediate sets. -/
theorem eval_kpair_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPair : ∀ a b : U, doubleton a.val b.val ∈ U) (e : Fin 3 → U) :
    U ⊧/e kpair.dfn ↔ (e 0).val = ⟨(e 1).val, (e 2).val⟩ₖ := by
  have hEval : U ⊧/e kpair.dfn ↔
      ∀ s : U, s.val = ({(e 1).val} : V) →
        ∀ t : U, t.val = doubleton (e 1).val (e 2).val →
          (e 0).val = doubleton s.val t.val := by
    simp [kpair.dfn, eval_singleton_subtype_iff hU, eval_doubleton_subtype_iff hU]
  rw [hEval]
  constructor
  · intro h
    let s : U := ⟨doubleton (e 1).val (e 1).val, hPair (e 1) (e 1)⟩
    let t : U := ⟨doubleton (e 1).val (e 2).val, hPair (e 1) (e 2)⟩
    simpa [s, t, kpair, ← pair_eq_doubleton] using h s rfl t rfl
  · intro h s hs t ht
    rw [hs, ht]
    simpa [kpair, ← pair_eq_doubleton] using h


local instance primitiveCarrierStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
/-- Relativized evaluation of any fixed closed formula can use the
induced carrier without postulating a model structure on that carrier. -/
theorem evalInSet_closed_subtype_iff {n : ℕ} (A : V)
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ A) :
    evalInSet A e Empty.elim φ ↔
      {x : V // x ∈ A} ⊧/(fun i ↦ ⟨e i, he i⟩) φ := by
  have h := evalInSet_iff_subtype A φ (fun i ↦ ⟨e i, he i⟩) Empty.elim
  have hFree : (Subtype.val ∘ (Empty.elim : Empty → {x : V // x ∈ A})) =
      (Empty.elim : Empty → V) := Subsingleton.elim _ _
  simpa only [hFree] using h.symm

variable [V ⊧ₘ* 𝗭𝗙]

/-- The quoted empty predicate has its actual ambient meaning in a
transitive carrier. This does not claim that its literal syntax is Δ₀. -/
theorem internalSetEval_quote_isEmpty {A : V} (hA : IsTransitive A)
    (e : Fin 1 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence isEmpty) ↔ e 0 = ∅ := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) isEmpty e he,
    evalInSet_closed_subtype_iff A isEmpty e he]
  change (∀ y : {x : V // x ∈ A}, y.val ∉ e 0) ↔ e 0 = ∅
  rw [← isEmpty_iff_eq_empty]
  constructor
  · intro h y hy
    exact h ⟨y, hA.transitive (e 0) (he 0) y hy⟩ hy
  · intro h y
    exact h y.val

theorem internalSetEval_quote_isSucc {A : V} (hA : IsTransitive A)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence isSucc) ↔ e 0 = succ (e 1) := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) isSucc e he,
    evalInSet_closed_subtype_iff A isSucc e he]
  exact eval_isSucc_subtype_iff (fun a ha b hb ↦ hA.transitive a ha b hb) _

theorem internalSetEval_quote_doubleton {A : V} (hA : IsTransitive A)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence doubleton.dfn) ↔
        e 0 = doubleton (e 1) (e 2) := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) doubleton.dfn e he,
    evalInSet_closed_subtype_iff A doubleton.dfn e he]
  exact eval_doubleton_subtype_iff (fun a ha b hb ↦ hA.transitive a ha b hb) _

theorem internalSetEval_quote_singleton {A : V} (hA : IsTransitive A)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence singleton.dfn) ↔
        e 0 = ({e 1} : V) := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) singleton.dfn e he,
    evalInSet_closed_subtype_iff A singleton.dfn e he]
  exact eval_singleton_subtype_iff (fun a ha b hb ↦ hA.transitive a ha b hb) _

/-- Intermediate graph witnesses really belong to the carrier under the
explicit doubleton-closure premise. No ZF axioms are imposed on A itself. -/
theorem internalSetEval_quote_kpair {A : V} (hA : IsTransitive A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence kpair.dfn) ↔
        e 0 = ⟨e 1, e 2⟩ₖ := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) kpair.dfn e he,
    evalInSet_closed_subtype_iff A kpair.dfn e he]
  exact eval_kpair_subtype_iff (fun a ha b hb ↦ hA.transitive a ha b hb)
    (fun x y ↦ hPair x.val x.property y.val y.property) _

end LO.FirstOrder.SetTheory

