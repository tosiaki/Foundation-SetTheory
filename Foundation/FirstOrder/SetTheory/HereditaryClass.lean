module

public import Foundation.FirstOrder.SetTheory.MembershipRecursion

@[expose] public section

namespace LO.FirstOrder.SetTheory

open scoped Classical

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The accepting value is 1 and the rejecting value is 0. The input set
is recovered as the domain of its recursive history. -/
noncomputable def hereditaryClassStep (P : V → Prop) (r : V) : V :=
  if P (domain r) ∧ (∀ y ∈ domain r, ⟨y, (1 : V)⟩ₖ ∈ r) then 1 else 0

instance hereditaryClassStep.definable (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ℒₛₑₜ-function₁[V] (hereditaryClassStep P) := by
  letI := hP
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      ((P (domain (v 1)) ∧ ∀ y ∈ domain (v 1), ⟨y, (1 : V)⟩ₖ ∈ v 1) ∧ v 0 = 1) ∨
      (¬ (P (domain (v 1)) ∧ ∀ y ∈ domain (v 1), ⟨y, (1 : V)⟩ₖ ∈ v 1) ∧ v 0 = 0)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = hereditaryClassStep P (v 1) ↔ _
  unfold hereditaryClassStep
  split <;> simp_all

omit [V ⊧ₘ* 𝗭𝗙] in
lemma hereditaryClassStep_eq_one_iff (P : V → Prop) (r : V) :
    hereditaryClassStep P r = 1 ↔ P (domain r) ∧ ∀ y ∈ domain r, ⟨y, (1 : V)⟩ₖ ∈ r := by
  simp [hereditaryClassStep]

noncomputable def hereditaryClassValue (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) : V → V :=
  membershipRecursion (hereditaryClassStep P) (hereditaryClassStep.definable P hP)

instance hereditaryClassValue.definable (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ℒₛₑₜ-function₁[V] (hereditaryClassValue P hP) :=
  membershipRecursion.definable _ _

theorem hereditaryClassValue_two_valued (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (x : V) :
    hereditaryClassValue P hP x = 0 ∨ hereditaryClassValue P hP x = 1 := by
  unfold hereditaryClassValue
  rw [membershipRecursion_eq]
  unfold hereditaryClassStep
  split <;> simp

/-- The hereditary part of P: membership in P at this set and throughout
its membership descendants. Constructed by two-valued membership recursion. -/
def hereditaryClass (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (x : V) : Prop :=
  hereditaryClassValue P hP x = 1

instance hereditaryClass.definable (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ℒₛₑₜ-predicate[V] (hereditaryClass P hP) := by
  unfold hereditaryClass
  definability

theorem hereditaryClass_iff (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (x : V) :
    hereditaryClass P hP x ↔ P x ∧ ∀ y ∈ x, hereditaryClass P hP y := by
  unfold hereditaryClass hereditaryClassValue
  rw [membershipRecursion_eq, hereditaryClassStep_eq_one_iff, domain_classFunctionRestriction]
  simp only [kpair_mem_classFunctionRestriction]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, fun y hym ↦ (hy y hym).2.symm⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, fun y hym ↦ ⟨hym, (hy y hym).symm⟩⟩

theorem hereditaryClass_subset (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ∀ x : V, hereditaryClass P hP x → P x := fun x hx ↦ (hereditaryClass_iff P hP x).mp hx |>.1

theorem hereditaryClass_isTransitive (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    IsTransitiveClass (hereditaryClass P hP) :=
  fun x hx ↦ (hereditaryClass_iff P hP x).mp hx |>.2

theorem hereditaryClass_unique (P Q : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P) (hQ : ℒₛₑₜ-predicate[V] Q)
    (hEq : ∀ x : V, Q x ↔ P x ∧ ∀ y ∈ x, Q y) : Q = hereditaryClass P hP := by
  letI := hQ
  letI := hP
  have hall : ∀ x : V, Q x ↔ hereditaryClass P hP x := by
    apply membership_induction (P := fun x ↦ Q x ↔ hereditaryClass P hP x)
      (Language.Definable.biconditional hQ (hereditaryClass.definable P hP))
    intro x ih
    rw [hEq x, hereditaryClass_iff]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hx, fun y hym ↦ (ih y hym).mp (hy y hym)⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx, fun y hym ↦ (ih y hym).mpr (hy y hym)⟩
  funext x
  exact propext (hall x)

theorem existsUnique_hereditaryClass (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ∃! Q : V → Prop, (ℒₛₑₜ-predicate[V] Q) ∧ ∀ x : V, Q x ↔ P x ∧ ∀ y ∈ x, Q y := by
  refine ⟨hereditaryClass P hP, ⟨hereditaryClass.definable P hP, hereditaryClass_iff P hP⟩, ?_⟩
  intro Q hQ
  exact hereditaryClass_unique P Q hP hQ.1 hQ.2

/-- Equivalently, the construction is the greatest definable transitive
subclass of P. This is a subclass construction, not a transitive superset. -/
theorem hereditaryClass_greatest (P Q : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P) (hQ : ℒₛₑₜ-predicate[V] Q)
    (hT : IsTransitiveClass Q) (hSub : ∀ x : V, Q x → P x) :
    ∀ x : V, Q x → hereditaryClass P hP x := by
  apply membership_induction_on_class Q (hereditaryClass P hP) hQ
    (hereditaryClass.definable P hP) hT
  intro x hx ih
  exact (hereditaryClass_iff P hP x).mpr ⟨hSub x hx, ih⟩

theorem hereditaryClass_iff_of_isTransitive (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hT : IsTransitiveClass P) (x : V) : hereditaryClass P hP x ↔ P x :=
  ⟨hereditaryClass_subset P hP x, hereditaryClass_greatest P P hP hP hT (fun _ h ↦ h) x⟩

@[simp] theorem hereditaryClass_empty_iff (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    hereditaryClass P hP ∅ ↔ P ∅ := by
  rw [hereditaryClass_iff]
  simp

end LO.FirstOrder.SetTheory
