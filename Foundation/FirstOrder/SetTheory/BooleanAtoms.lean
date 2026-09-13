module

public import Foundation.FirstOrder.SetTheory.BooleanInterval

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A nonzero element with no element strictly between zero and itself.
The ambient Boolean algebra axioms are supplied separately. -/
def IsBooleanAtom (B m z a : V) : Prop :=
  a ∈ B ∧ a ≠ z ∧ ∀ b ∈ booleanInterval B m a, b = z ∨ b = a

instance IsBooleanAtom.definable : ℒₛₑₜ-relation₄[V] IsBooleanAtom := by
  unfold IsBooleanAtom
  definability

/-- Every nonzero element has an atom below it. -/
def IsAtomicBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧
    ∀ a ∈ B, a ≠ z → ∃ b ∈ booleanInterval B m a, IsBooleanAtom B m z b

/-- A Boolean algebra with no atoms. -/
def IsAtomlessBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ a : V, ¬ IsBooleanAtom B m z a

instance IsAtomicBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsAtomicBooleanAlgebraOn (V := V)) := by
  unfold IsAtomicBooleanAlgebraOn IsBooleanAlgebraOn IsBooleanAtom
  aesop (config := { maxRuleApplications := 1000, terminal := true }) (rule_sets := [Definability])

instance IsAtomlessBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsAtomlessBooleanAlgebraOn (V := V)) := by
  unfold IsAtomlessBooleanAlgebraOn IsBooleanAlgebraOn IsBooleanAtom
  aesop (config := { maxRuleApplications := 1000, terminal := true }) (rule_sets := [Definability])

theorem IsAtomicBooleanAlgebraOn.isBooleanAlgebra {B j m c z o : V}
    (h : IsAtomicBooleanAlgebraOn B j m c z o) : IsBooleanAlgebraOn B j m c z o := h.1

theorem IsAtomlessBooleanAlgebraOn.isBooleanAlgebra {B j m c z o : V}
    (h : IsAtomlessBooleanAlgebraOn B j m c z o) : IsBooleanAlgebraOn B j m c z o := h.1

theorem IsAtomicBooleanAlgebraOn.exists_atom_le {B j m c z o a : V}
    (h : IsAtomicBooleanAlgebraOn B j m c z o) (ha : a ∈ B) (haz : a ≠ z) :
    ∃ b : V, IsBooleanAtom B m z b ∧ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := by
  obtain ⟨b, hb, hAtom⟩ := h.2 a ha haz
  exact ⟨b, hAtom, ((h.1.mem_interval_iff_le ha).mp hb).2⟩

theorem IsAtomicBooleanAlgebraOn.not_atomless {B j m c z o : V}
    (h : IsAtomicBooleanAlgebraOn B j m c z o) : ¬ IsAtomlessBooleanAlgebraOn B j m c z o := by
  intro hNo
  obtain ⟨a, _, ha⟩ := h.2 o h.1.one_mem h.1.zero_ne_one.symm
  exact hNo.2 a ha

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem atom_iff_minimal_nonzero (a : V) : IsBooleanAtom B m z a ↔
    a ∈ B ∧ a ≠ z ∧ ∀ b ∈ B, ⟨b, a⟩ₖ ∈ booleanOrder B m c z → b = z ∨ b = a := by
  constructor
  · intro ha
    exact ⟨ha.1, ha.2.1, fun b hb hba ↦ ha.2.2 b ((h.mem_interval_iff_le ha.1).mpr ⟨hb, hba⟩)⟩
  · intro ha
    refine ⟨ha.1, ha.2.1, fun b hb ↦ ?_⟩
    obtain ⟨hbB, hba⟩ := (h.mem_interval_iff_le ha.1).mp hb
    exact ha.2.2 b hbB hba

theorem atom_iff_interval_eq_pair {a : V} (ha : a ∈ B) (haz : a ≠ z) :
    IsBooleanAtom B m z a ↔ booleanInterval B m a = {z, a} := by
  constructor
  · intro hAtom
    apply subset_antisymm
    · intro b hb
      simpa using hAtom.2.2 b hb
    · intro b hb
      have he : b = z ∨ b = a := by simpa using hb
      rcases he with rfl | rfl
      · exact h.interval_zero_mem ha
      · exact h.interval_top_mem ha
  · intro he
    refine ⟨ha, haz, ?_⟩
    intro b hb
    rw [he] at hb
    simpa using hb

/-- Atomlessness is equivalently the existence of a strictly smaller nonzero
element below every nonzero element. No choice of such elements is asserted. -/
theorem atomless_iff_nonzero_has_smaller : IsAtomlessBooleanAlgebraOn B j m c z o ↔
    ∀ a ∈ B, a ≠ z → ∃ b ∈ B, b ≠ z ∧ b ≠ a ∧ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro hNo a ha haz
    by_contra hNone
    apply hNo.2 a
    refine ⟨ha, haz, ?_⟩
    intro b hb
    by_cases hbz : b = z
    · exact Or.inl hbz
    by_cases hba : b = a
    · exact Or.inr hba
    obtain ⟨hbB, hle⟩ := (h.mem_interval_iff_le ha).mp hb
    exact (hNone ⟨b, hbB, hbz, hba, hle⟩).elim
  · intro hSplit
    refine ⟨h, ?_⟩
    intro a hAtom
    obtain ⟨b, hb, hbz, hba, hle⟩ := hSplit a hAtom.1 hAtom.2.1
    rcases hAtom.2.2 b ((h.mem_interval_iff_le hAtom.1).mpr ⟨hb, hle⟩) with he | he
    · exact hbz he
    · exact hba he

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
