module

public import Foundation.FirstOrder.SetTheory.BooleanCompleteness
public import Foundation.FirstOrder.SetTheory.BooleanOrderIsomorphism

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Order density, not topological density: every nonzero ambient element
has a nonzero subalgebra element below it. -/
def IsDenseBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  IsBooleanSubalgebraOn A B j m c z o ∧
    ∀ b ∈ B, b ≠ z → ∃ a ∈ A, a ≠ z ∧ ⟨a, b⟩ₖ ∈ booleanOrder B m c z

instance IsDenseBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsDenseBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsDenseBooleanSubalgebraOn IsBooleanSubalgebraOn booleanOrder booleanDifference
  definability

/-- A completion of the specified internal algebra. Its operations restrict
to the given operations on A; zero and one are shared. No choice is built
into this definition. -/
def IsBooleanCompletionOn (A j m c z o B J M C : V) : Prop :=
  IsCompleteBooleanAlgebraOn B J M C z o ∧ IsDenseBooleanSubalgebraOn A B J M C z o ∧
    j = J ↾ (A ×ˢ A) ∧ m = M ↾ (A ×ˢ A) ∧ c = C ↾ A

instance IsBooleanCompletionOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 10 → V ↦ IsBooleanCompletionOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9)) := by
  unfold IsBooleanCompletionOn
  apply Language.Definable.and
  · exact IsCompleteBooleanAlgebraOn.definable.retraction ![6, 7, 8, 9, 4, 5]
  · apply Language.Definable.and
    · exact IsDenseBooleanSubalgebraOn.definable.retraction ![0, 6, 7, 8, 9, 4, 5]
    · definability

/-- The lower cut on A determined by x in the relation R. -/
noncomputable def booleanLowerCut (A R x : V) : V := {a ∈ A ; ⟨a, x⟩ₖ ∈ R}

@[simp] theorem mem_booleanLowerCut {A R x a : V} :
    a ∈ booleanLowerCut A R x ↔ a ∈ A ∧ ⟨a, x⟩ₖ ∈ R := mem_sep_iff

instance booleanLowerCut.definable : ℒₛₑₜ-function₃[V] booleanLowerCut := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H A R x : V ↦ ∀ a, a ∈ H ↔ a ∈ A ∧ ⟨a, x⟩ₖ ∈ R) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = booleanLowerCut (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_booleanLowerCut]

namespace IsDenseBooleanSubalgebraOn
variable {A B j m c z o : V} (hA : IsDenseBooleanSubalgebraOn A B j m c z o)
variable (hB : IsBooleanAlgebraOn B j m c z o)
include hA hB

/-- Density detects order by testing only elements of the subalgebra. -/
theorem order_iff {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ⟨x, y⟩ₖ ∈ booleanOrder B m c z ↔
      ∀ a ∈ A, ⟨a, x⟩ₖ ∈ booleanOrder B m c z → ⟨a, y⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro hxy a ha hax
    exact hB.order_trans (hA.1.subset_carrier a ha) hx hy hax hxy
  · intro hTest
    by_contra hNot
    have hDiff : booleanDifference m c x y ≠ z :=
      fun he ↦ hNot (mem_booleanOrder.mpr ⟨hx, hy, he⟩)
    obtain ⟨a, ha, haz, haDiff⟩ := hA.2 _ (hB.difference_mem hx hy) hDiff
    letI := hB.carrierAlgebra
    let a' : {t : V // t ∈ B} := ⟨a, hA.1.subset_carrier a ha⟩
    let x' : {t : V // t ∈ B} := ⟨x, hx⟩
    let y' : {t : V // t ∈ B} := ⟨y, hy⟩
    have hd : a' ≤ x' ⊓ y'ᶜ := haDiff
    have hax : a' ≤ x' := hd.trans inf_le_left
    have hac : a' ≤ y'ᶜ := hd.trans inf_le_right
    have hay : a' ≤ y' := hTest a ha hax
    have hb : a' ≤ ⊥ := by simpa using le_inf hay hac
    exact haz (congrArg Subtype.val (le_antisymm hb bot_le))

theorem lowerCut_eq_iff {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    booleanLowerCut A (booleanOrder B m c z) x = booleanLowerCut A (booleanOrder B m c z) y ↔ x = y := by
  constructor
  · intro he
    apply hB.order_antisymm hx hy
    · apply (hA.order_iff hB hx hy).mpr
      intro a ha hax
      exact (mem_booleanLowerCut.mp (he ▸ mem_booleanLowerCut.mpr ⟨ha, hax⟩)).2
    · apply (hA.order_iff hB hy hx).mpr
      intro a ha hay
      exact (mem_booleanLowerCut.mp (he.symm ▸ mem_booleanLowerCut.mpr ⟨ha, hay⟩)).2
  · rintro rfl
    rfl

/-- Every element is the join of its lower cut on a dense subalgebra.
The existence of this particular join does not require completeness. -/
theorem join_lowerCut {x : V} (hx : x ∈ B) :
    IsBooleanJoin B m c z (booleanLowerCut A (booleanOrder B m c z) x) x := by
  refine ⟨⟨hx, fun a ha ↦ (mem_booleanLowerCut.mp ha).2⟩, ?_⟩
  intro y hy
  exact (hA.order_iff hB hx hy.1).mpr (fun a ha hax ↦ hy.2 a (mem_booleanLowerCut.mpr ⟨ha, hax⟩))

end IsDenseBooleanSubalgebraOn

namespace IsBooleanCompletionOn
variable {A j m c z o B J M C : V} (h : IsBooleanCompletionOn A j m c z o B J M C)
include h

theorem source_algebra : IsBooleanAlgebraOn A j m c z o := by
  rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  exact h.2.1.1.isBooleanAlgebra_restrict h.1.1

theorem order_on_source {a b : V} (ha : a ∈ A) (hb : b ∈ A) :
    ⟨a, b⟩ₖ ∈ booleanOrder B M C z ↔ ⟨a, b⟩ₖ ∈ booleanOrder A m c z := by
  rw [h.1.1.order_iff_meet_eq (h.2.1.1.subset_carrier a ha) (h.2.1.1.subset_carrier b hb),
    h.source_algebra.order_iff_meet_eq ha hb]
  have hm := h.source_algebra.meet_function
  rw [h.2.2.2.1] at hm
  rw [h.2.2.2.1, restrict_value_eq_on_domain h.1.1.meet_function hm (kpair_mem_iff.mpr ⟨ha, hb⟩)]

theorem compl_on_source {a : V} (ha : a ∈ A) : C ‘ a = c ‘ a := by
  have hc := h.source_algebra.compl_function
  rw [h.2.2.2.2] at hc
  rw [h.2.2.2.2, restrict_value_eq_on_domain h.1.1.compl_function hc ha]

end IsBooleanCompletionOn
end LO.FirstOrder.SetTheory
