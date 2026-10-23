module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitMonotonicity
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation
public import Mathlib.Data.List.TakeDrop

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The native set of labels occurring in an external finite trace.
Only the supplied finite list is quoted, not an arbitrary external map. -/
noncomputable def internalSetTaitTraceLabels (l : List V) : V := by
  classical
  exact quoteInternalFiniteSet id l.toFinset

@[simp] theorem mem_internalSetTaitTraceLabels {l : List V} {x : V} :
    x ∈ internalSetTaitTraceLabels l ↔ x ∈ l := by
  classical
  simp only [internalSetTaitTraceLabels, mem_quoteInternalFiniteSet, id_eq,
    List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem internalSetTaitTraceLabels_append (l k : List V) :
    internalSetTaitTraceLabels (l ++ k) =
      internalSetTaitTraceLabels l ∪ internalSetTaitTraceLabels k := by
  ext x
  simp only [mem_internalSetTaitTraceLabels, List.mem_append, mem_union_iff]

theorem internalSetTaitTraceLabels_mono {l k : List V} (h : l ⊆ k) :
    internalSetTaitTraceLabels l ⊆ internalSetTaitTraceLabels k :=
  fun _ hx ↦ mem_internalSetTaitTraceLabels.mpr (h (mem_internalSetTaitTraceLabels.mp hx))

variable [V ⊧ₘ* 𝗭𝗙]

/-- A meta-level externally finite trace of native sequents. Each row is
checked against the native set of earlier labels. This definition does not
replace the separately defined native internally finite proof predicate. -/
def IsInternalSetTaitTrace (T : V) (l : List V) : Prop :=
  ∀ i (hi : i < l.length),
    IsInternalSetTaitRule T (internalSetTaitTraceLabels (l.take i)) l[i]

theorem IsInternalSetTaitTrace.step {T : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l) (i : ℕ) (hi : i < l.length) :
    IsInternalSetTaitRule T (internalSetTaitTraceLabels (l.take i)) l[i] := hl i hi

theorem isInternalSetTaitTrace_nil (T : V) : IsInternalSetTaitTrace T ([] : List V) := by
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

theorem IsInternalSetTaitTrace.mono {T U : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l) (hTU : T ⊆ U) : IsInternalSetTaitTrace U l :=
  fun i hi ↦ (hl.step i hi).mono hTU (subset_refl _)

/-- Appending traces retains every earlier premise. Rule monotonicity
moves each row of the second trace to its enlarged native history. -/
theorem IsInternalSetTaitTrace.append {T : V} {l k : List V}
    (hl : IsInternalSetTaitTrace T l) (hk : IsInternalSetTaitTrace T k) :
    IsInternalSetTaitTrace T (l ++ k) := by
  intro i hi
  by_cases hil : i < l.length
  · simpa only [List.take_append_of_le_length (Nat.le_of_lt hil),
      List.getElem_append_left hil] using hl.step i hil
  · have hle : l.length ≤ i := Nat.le_of_not_gt hil
    have hik : i - l.length < k.length := by
      simp only [List.length_append] at hi
      omega
    rw [List.getElem_append_right hle]
    apply (hk.step (i - l.length) hik).mono (subset_refl T)
    intro p hp
    apply mem_internalSetTaitTraceLabels.mpr
    have hp' := mem_internalSetTaitTraceLabels.mp hp
    rw [List.take_append]
    exact List.mem_append.mpr (Or.inr hp')

theorem IsInternalSetTaitTrace.snoc {T Γ : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l)
    (hΓ : IsInternalSetTaitRule T (internalSetTaitTraceLabels l) Γ) :
    IsInternalSetTaitTrace T (l ++ [Γ]) := by
  intro i hi
  by_cases hil : i < l.length
  · simpa only [List.take_append_of_le_length (Nat.le_of_lt hil),
      List.getElem_append_left hil] using hl.step i hil
  · have he : i = l.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      Nat.sub_self, List.getElem_cons_zero] using hΓ

end LO.FirstOrder.SetTheory

