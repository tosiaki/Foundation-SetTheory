module

public import Foundation.FirstOrder.SetTheory.TransitiveClosure

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The predecessor class of x, with predecessors restricted to C. -/
def relationExtension (C : V → Prop) (R : V → V → Prop) (x y : V) : Prop :=
  C y ∧ R y x

instance relationExtension.definable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R) (x : V) :
    ℒₛₑₜ-predicate[V] (relationExtension C R x) := by
  letI := hC
  letI := hR
  unfold relationExtension
  definability

/-- Set-likeness is required only at members of the source class. -/
def IsSetLikeClassRelation (C : V → Prop) (R : V → V → Prop) : Prop :=
  ∀ x : V, C x → ∃ E : V, ∀ y : V, y ∈ E ↔ relationExtension C R x y

/-- Internal well-foundedness: minimality for nonempty internal sets,
together with set-sized predecessor classes. This does not assert external
well-foundedness of the ambient model. -/
structure IsWellFoundedClassRelation (C : V → Prop) (R : V → V → Prop) : Prop where
  setLike : IsSetLikeClassRelation C R
  minimal : ∀ A : V, (∀ x ∈ A, C x) → (∃ x : V, x ∈ A) →
    ∃ x ∈ A, ∀ y ∈ A, ¬ R y x

theorem isSetLikeClassRelation_of_set (A : V) (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) : IsSetLikeClassRelation (fun x ↦ x ∈ A) R := by
  letI := hR
  intro x _
  exact ⟨{y ∈ A ; R y x}, fun y ↦ mem_sep_iff⟩

/-- Separation supplies the predecessor set even when C is not transitive. -/
theorem membership_isWellFoundedClassRelation (C : V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) : IsWellFoundedClassRelation C (fun y x ↦ y ∈ x) := by
  letI := hC
  constructor
  · intro x _
    refine ⟨{y ∈ x ; C y}, ?_⟩
    intro y
    simp only [mem_sep_iff, relationExtension, and_comm]
  · intro A _ hA
    letI : IsNonempty A := ⟨hA⟩
    exact foundation A

variable [V ⊧ₘ* 𝗭𝗙]

section Closure

variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hSmall : IsSetLikeClassRelation C R)

include hSmall in
omit [V ⊧ₘ* 𝗭𝗙] in
theorem exists_relationExtensionSet (x : V) :
    ∃ E : V, ∀ y : V, y ∈ E ↔ C x ∧ relationExtension C R x y := by
  classical
  by_cases hx : C x
  · obtain ⟨E, hE⟩ := hSmall x hx
    exact ⟨E, fun y ↦ by simpa [hx] using hE y⟩
  · exact ⟨∅, fun y ↦ by simp [hx]⟩

/-- The unique predecessor set at members of C, extended by ∅ off C. -/
noncomputable def relationExtensionSet (x : V) : V :=
  Classical.choose (exists_relationExtensionSet C R hSmall x)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_relationExtensionSet (x y : V) :
    y ∈ relationExtensionSet C R hSmall x ↔ C x ∧ C y ∧ R y x :=
  Classical.choose_spec (exists_relationExtensionSet C R hSmall x) y

include hC hR in
instance relationExtensionSet.definable :
    ℒₛₑₜ-function₁[V] (relationExtensionSet C R hSmall) := by
  letI := hC
  letI := hR
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      ∀ y : V, y ∈ v 0 ↔ C (v 1) ∧ C y ∧ R y (v 1)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = relationExtensionSet C R hSmall (v 1) ↔ _
  rw [mem_ext_iff]
  simp only [mem_relationExtensionSet]

/-- One step: union of the predecessor sets of the elements of X.
Replacement collects unique sets, so no choice axiom is required. -/
noncomputable def relationPredecessorUnion (X : V) : V :=
  letI := relationExtensionSet.definable C R hC hR hSmall
  ⋃ˢ repl X (fun x E ↦ E = relationExtensionSet C R hSmall x) (by definability)
    (fun x ↦ ⟨_, rfl, fun _ h ↦ h⟩)

lemma mem_relationPredecessorUnion (X y : V) :
    y ∈ relationPredecessorUnion C R hC hR hSmall X ↔
      ∃ x ∈ X, C x ∧ C y ∧ R y x := by
  simp only [relationPredecessorUnion, mem_sUnion_iff, mem_repl_iff]
  constructor
  · rintro ⟨E, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, (mem_relationExtensionSet C R hSmall x y).mp hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (mem_relationExtensionSet C R hSmall x y).mpr hy⟩

instance relationPredecessorUnion.definable :
    ℒₛₑₜ-function₁[V] (relationPredecessorUnion C R hC hR hSmall) := by
  letI := hC
  letI := hR
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      ∀ y : V, y ∈ v 0 ↔ ∃ x ∈ v 1, C x ∧ C y ∧ R y x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = relationPredecessorUnion C R hC hR hSmall (v 1) ↔ _
  rw [mem_ext_iff]
  simp only [mem_relationPredecessorUnion]

noncomputable def relationClosureStage (X n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep X (relationPredecessorUnion C R hC hR hSmall)) n

instance relationClosureStage.definable₂ :
    ℒₛₑₜ-function₂[V] (relationClosureStage C R hC hR hSmall) :=
  IsOrdinal.transfiniteRecursionValueFnVar_definable
    (Φ := fun X ↦ IsOrdinal.SuccLimitRecursionStep X (relationPredecessorUnion C R hC hR hSmall))
    (IsOrdinal.succLimitRecursionStep_definable_varInit _
      (relationPredecessorUnion.definable C R hC hR hSmall))

instance relationClosureStage.definable (X : V) :
    ℒₛₑₜ-function₁[V] (relationClosureStage C R hC hR hSmall X) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable X _
      (relationPredecessorUnion.definable C R hC hR hSmall))

lemma relationClosureStage_zero (X : V) : relationClosureStage C R hC hR hSmall X 0 = X :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn X _
    (relationPredecessorUnion.definable C R hC hR hSmall)

lemma relationClosureStage_succ (X : V) {n : V} (hn : n ∈ (ω : V)) :
    relationClosureStage C R hC hR hSmall X (succ n) =
      relationPredecessorUnion C R hC hR hSmall (relationClosureStage C R hC hR hSmall X n) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn X _
    (relationPredecessorUnion.definable C R hC hR hSmall) (IsOrdinal.of_mem hn)

/-- The internal ω-union of predecessor iterations, starting with X itself. -/
noncomputable def relationClosure (X : V) : V :=
  ⋃ˢ repl ω (fun n E ↦ E = relationClosureStage C R hC hR hSmall X n) (by definability)
    (fun n ↦ ⟨_, rfl, fun _ h ↦ h⟩)

lemma mem_relationClosure (X y : V) :
    y ∈ relationClosure C R hC hR hSmall X ↔
      ∃ n ∈ (ω : V), y ∈ relationClosureStage C R hC hR hSmall X n := by
  simp only [relationClosure, mem_sUnion_iff, mem_repl_iff]
  constructor
  · rintro ⟨E, ⟨n, hn, rfl⟩, hy⟩
    exact ⟨n, hn, hy⟩
  · rintro ⟨n, hn, hy⟩
    exact ⟨_, ⟨n, hn, rfl⟩, hy⟩

instance relationClosure.definable :
    ℒₛₑₜ-function₁[V] (relationClosure C R hC hR hSmall) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      ∀ y : V, y ∈ v 0 ↔ ∃ n ∈ (ω : V), y ∈ relationClosureStage C R hC hR hSmall (v 1) n) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = relationClosure C R hC hR hSmall (v 1) ↔ _
  rw [mem_ext_iff]
  simp only [mem_relationClosure]

theorem subset_relationClosure (X : V) : X ⊆ relationClosure C R hC hR hSmall X := by
  intro y hy
  apply (mem_relationClosure C R hC hR hSmall X y).mpr
  exact ⟨0, zero_mem_ω, (relationClosureStage_zero C R hC hR hSmall X).symm ▸ hy⟩

theorem relationClosure_closed (X : V) {x y : V}
    (hx : x ∈ relationClosure C R hC hR hSmall X) (hxC : C x) (hyC : C y) (hyx : R y x) :
    y ∈ relationClosure C R hC hR hSmall X := by
  obtain ⟨n, hn, hxn⟩ := (mem_relationClosure C R hC hR hSmall X x).mp hx
  apply (mem_relationClosure C R hC hR hSmall X y).mpr
  refine ⟨succ n, ω_succ_closed hn, ?_⟩
  rw [relationClosureStage_succ C R hC hR hSmall X hn]
  exact (mem_relationPredecessorUnion C R hC hR hSmall _ y).mpr ⟨x, hxn, hxC, hyC, hyx⟩

theorem relationClosure_subset_class (X : V) (hX : ∀ x ∈ X, C x) :
    ∀ y ∈ relationClosure C R hC hR hSmall X, C y := by
  letI := hC
  have hStages : ∀ n ∈ (ω : V), ∀ y ∈ relationClosureStage C R hC hR hSmall X n, C y := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ relationClosureStage C R hC hR hSmall X n, C y) (by definability)
    · simpa only [relationClosureStage_zero] using hX
    · intro n hn _ y hy
      rw [relationClosureStage_succ C R hC hR hSmall X hn] at hy
      obtain ⟨x, _, _, hyC, _⟩ := (mem_relationPredecessorUnion C R hC hR hSmall _ y).mp hy
      exact hyC
  intro y hy
  obtain ⟨n, hn, hyn⟩ := (mem_relationClosure C R hC hR hSmall X y).mp hy
  exact hStages n hn y hyn

end Closure

/-- A nonempty definable subclass has a minimal element in the whole
subclass, not merely in a bounding set. -/
theorem IsWellFoundedClassRelation.exists_minimal_subclass
    {C : V → Prop} {R : V → V → Prop} (hWF : IsWellFoundedClassRelation C R)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hSub : ∀ x : V, P x → C x) (hNonempty : ∃ x : V, P x) :
    ∃ x : V, P x ∧ ∀ y : V, P y → ¬ R y x := by
  letI := hP
  obtain ⟨a, ha⟩ := hNonempty
  let T := relationClosure C R hC hR hWF.setLike ({a} : V)
  let S : V := {x ∈ T ; P x}
  have haT : a ∈ T := subset_relationClosure C R hC hR hWF.setLike ({a} : V) a (by simp)
  obtain ⟨x, hxS, hMin⟩ := hWF.minimal S
    (fun y hy ↦ hSub y (mem_sep_iff.mp hy).2)
    ⟨a, mem_sep_iff.mpr ⟨haT, ha⟩⟩
  obtain ⟨hxT, hxP⟩ := mem_sep_iff.mp hxS
  refine ⟨x, hxP, ?_⟩
  intro y hyP hyx
  have hyT : y ∈ T := relationClosure_closed C R hC hR hWF.setLike ({a} : V)
    hxT (hSub x hxP) (hSub y hyP) hyx
  exact hMin y (mem_sep_iff.mpr ⟨hyT, hyP⟩) hyx

end LO.FirstOrder.SetTheory
