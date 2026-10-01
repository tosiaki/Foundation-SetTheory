module

public import Foundation.FirstOrder.SetTheory.BooleanGeneratedFilter
public import Foundation.FirstOrder.SetTheory.BooleanIdealCongruence
public import Foundation.FirstOrder.SetTheory.FilterCompleteness

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def BooleanUpperBound (B m c z H b : V) : Prop :=
  b ∈ B ∧ ∀ a ∈ H, ⟨a, b⟩ₖ ∈ booleanOrder B m c z

def IsBooleanJoin (B m c z H b : V) : Prop :=
  BooleanUpperBound B m c z H b ∧
    ∀ d : V, BooleanUpperBound B m c z H d → ⟨b, d⟩ₖ ∈ booleanOrder B m c z

instance BooleanUpperBound.definable : Language.DefinableRel₆ ℒₛₑₜ (BooleanUpperBound (V := V)) := by
  unfold BooleanUpperBound booleanOrder booleanDifference
  definability
instance IsBooleanJoin.definable : Language.DefinableRel₆ ℒₛₑₜ (IsBooleanJoin (V := V)) := by
  unfold IsBooleanJoin
  apply Language.Definable.and
  · exact BooleanUpperBound.definable
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact BooleanUpperBound.definable.retraction ![1, 2, 3, 4, 5, 0]
    · apply Language.DefinableRel.comp (P := Membership.mem)
      · exact Language.DefinableFunction₄.comp (F := booleanOrder)
          (by definability) (by definability) (by definability) (by definability)
      · definability

/-- Bounds include the empty family, whose join is zero and meet is one. -/
def IsCompleteBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ H : V, H ⊆ B →
    (∃ b, IsBooleanJoin B m c z H b) ∧ (∃ b, IsBooleanMeet B m c z H b)

def IsCardinalCompleteBooleanAlgebraOn (B j m c z o κ : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ H : V, H ⊆ B → H <# κ →
    (∃ b, IsBooleanJoin B m c z H b) ∧ (∃ b, IsBooleanMeet B m c z H b)

def IsSigmaCompleteBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ H : V, H ⊆ B → H ≤# (ω : V) →
    (∃ b, IsBooleanJoin B m c z H b) ∧ (∃ b, IsBooleanMeet B m c z H b)

/-- Closure under existing small joins. Ambient completeness is a separate
hypothesis, so this definition also applies to incomplete algebras. -/
def IsCardinalCompleteBooleanIdealOn (I B j m c z o κ : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧ ∀ H : V, H ⊆ I → H <# κ →
    ∀ b, IsBooleanJoin B m c z H b → b ∈ I

def IsCardinalCompleteBooleanFilterOn (F B j m c z o κ : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧ ∀ H : V, H ⊆ F → H <# κ →
    ∀ b, IsBooleanMeet B m c z H b → b ∈ F

def IsSigmaCompleteBooleanIdealOn (I B j m c z o : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧ ∀ H : V, H ⊆ I → H ≤# (ω : V) →
    ∀ b, IsBooleanJoin B m c z H b → b ∈ I

def IsSigmaCompleteBooleanFilterOn (F B j m c z o : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧ ∀ H : V, H ⊆ F → H ≤# (ω : V) →
    ∀ b, IsBooleanMeet B m c z H b → b ∈ F

instance IsCompleteBooleanAlgebraOn.definable : Language.DefinableRel₆ ℒₛₑₜ
    (IsCompleteBooleanAlgebraOn (V := V)) := by
  unfold IsCompleteBooleanAlgebraOn
  apply Language.Definable.and
  · exact IsBooleanAlgebraOn.definable
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.and
      · apply Language.Definable.exs
        exact IsBooleanJoin.definable.retraction ![2, 4, 5, 6, 1, 0]
      · apply Language.Definable.exs
        exact IsBooleanMeet.definable.retraction ![2, 4, 5, 6, 1, 0]
instance IsCardinalCompleteBooleanAlgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsCardinalCompleteBooleanAlgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsCardinalCompleteBooleanAlgebraOn
  apply Language.Definable.and
  · exact IsBooleanAlgebraOn.definable.retraction (fun i : Fin 6 ↦ Fin.castLE (by decide) i)
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.and
        · apply Language.Definable.exs
          exact IsBooleanJoin.definable.retraction ![2, 4, 5, 6, 1, 0]
        · apply Language.Definable.exs
          exact IsBooleanMeet.definable.retraction ![2, 4, 5, 6, 1, 0]
instance IsSigmaCompleteBooleanAlgebraOn.definable : Language.DefinableRel₆ ℒₛₑₜ
    (IsSigmaCompleteBooleanAlgebraOn (V := V)) := by
  unfold IsSigmaCompleteBooleanAlgebraOn
  apply Language.Definable.and
  · exact IsBooleanAlgebraOn.definable
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.and
        · apply Language.Definable.exs
          exact IsBooleanJoin.definable.retraction ![2, 4, 5, 6, 1, 0]
        · apply Language.Definable.exs
          exact IsBooleanMeet.definable.retraction ![2, 4, 5, 6, 1, 0]
instance IsCardinalCompleteBooleanIdealOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 8 → V ↦ IsCardinalCompleteBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsCardinalCompleteBooleanIdealOn
  apply Language.Definable.and
  · exact IsBooleanIdealOn.definable.retraction ![0, 1, 2, 3, 4, 5, 6]
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.all
        apply Language.Definable.imp
        · exact IsBooleanJoin.definable.retraction ![3, 5, 6, 7, 1, 0]
        · definability
instance IsCardinalCompleteBooleanFilterOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 8 → V ↦ IsCardinalCompleteBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsCardinalCompleteBooleanFilterOn
  apply Language.Definable.and
  · exact IsBooleanFilterOn.definable.retraction ![0, 1, 2, 3, 4, 5, 6]
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.all
        apply Language.Definable.imp
        · exact IsBooleanMeet.definable.retraction ![3, 5, 6, 7, 1, 0]
        · definability
instance IsSigmaCompleteBooleanIdealOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsSigmaCompleteBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsSigmaCompleteBooleanIdealOn
  apply Language.Definable.and
  · exact IsBooleanIdealOn.definable
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.all
        apply Language.Definable.imp
        · exact IsBooleanJoin.definable.retraction ![3, 5, 6, 7, 1, 0]
        · definability
instance IsSigmaCompleteBooleanFilterOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsSigmaCompleteBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsSigmaCompleteBooleanFilterOn
  apply Language.Definable.and
  · exact IsBooleanFilterOn.definable
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.all
        apply Language.Definable.imp
        · exact IsBooleanMeet.definable.retraction ![3, 5, 6, 7, 1, 0]
        · definability

namespace IsBooleanAlgebraOn
variable {B j m c z o H a b : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem booleanJoin_unique (ha : IsBooleanJoin B m c z H a)
    (hb : IsBooleanJoin B m c z H b) : a = b :=
  h.order_antisymm ha.1.1 hb.1.1 (ha.2 b hb.1) (hb.2 a ha.1)

theorem booleanMeet_unique (ha : IsBooleanMeet B m c z H a)
    (hb : IsBooleanMeet B m c z H b) : a = b :=
  h.order_antisymm ha.1.1 hb.1.1 (hb.2 a ha.1) (ha.2 b hb.1)

theorem booleanJoin_empty : IsBooleanJoin B m c z ∅ z :=
  ⟨⟨h.zero_mem, fun _ ha ↦ False.elim (not_mem_empty ha)⟩, fun _ hd ↦ h.zero_le hd.1⟩

theorem booleanMeet_empty : IsBooleanMeet B m c z ∅ o :=
  ⟨⟨h.one_mem, fun _ ha ↦ False.elim (not_mem_empty ha)⟩, fun _ hd ↦ h.le_one hd.1⟩

/-- Difference by a fixed element preserves every existing join. This is
the arbitrary distributive law used for quotient completeness. -/
theorem booleanJoin_difference_image {g : V} (hHB : H ⊆ B)
    (ha : IsBooleanJoin B m c z H a) (hb : b ∈ B)
    (hg : g ∈ B ^ H) (hgv : ∀ x ∈ H, g ‘ x = booleanDifference m c x b) :
    IsBooleanJoin B m c z (range g) (booleanDifference m c a b) := by
  letI := h.carrierAlgebra
  refine ⟨⟨h.difference_mem ha.1.1 hb, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := function_range_preimage hg hy
    rw [hgv x hx]
    change (⟨x, hHB x hx⟩ : {x : V // x ∈ B}) ⊓ ⟨c ‘ b, h.compl_mem hb⟩ ≤
      (⟨a, ha.1.1⟩ : {x : V // x ∈ B}) ⊓ ⟨c ‘ b, h.compl_mem hb⟩
    exact inf_le_inf_right (⟨c ‘ b, h.compl_mem hb⟩ : {x : V // x ∈ B})
      (show (⟨x, hHB x hx⟩ : {x : V // x ∈ B}) ≤ ⟨a, ha.1.1⟩ from ha.1.2 x hx)
  · intro d hd
    have hxd : ∀ (x : V) (hx : x ∈ H), (⟨x, hHB x hx⟩ : {x : V // x ∈ B}) ≤
        (⟨b, hb⟩ : {x : V // x ∈ B}) ⊔ ⟨d, hd.1⟩ := by
      intro x hx
      apply sdiff_le_iff.mp
      change ⟨booleanDifference m c x b, d⟩ₖ ∈ booleanOrder B m c z
      rw [← hgv x hx]
      exact hd.2 _ (value_mem_range hg hx)
    exact sdiff_le_iff.mpr (show (⟨a, ha.1.1⟩ : {x : V // x ∈ B}) ≤
      (⟨b, hb⟩ : {x : V // x ∈ B}) ⊔ ⟨d, hd.1⟩ from
      ha.2 _ ⟨h.join_mem hb hd.1, hxd⟩)

end IsBooleanAlgebraOn

variable [V ⊧ₘ* 𝗭𝗙]

theorem isSigmaCompleteBooleanAlgebraOn_iff_cardinalComplete_omega_one {B j m c z o : V} :
    IsSigmaCompleteBooleanAlgebraOn B j m c z o ↔
      IsCardinalCompleteBooleanAlgebraOn B j m c z o (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteBooleanAlgebraOn, IsCardinalCompleteBooleanAlgebraOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

theorem isSigmaCompleteBooleanIdealOn_iff_cardinalComplete_omega_one {I B j m c z o : V} :
    IsSigmaCompleteBooleanIdealOn I B j m c z o ↔
      IsCardinalCompleteBooleanIdealOn I B j m c z o (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteBooleanIdealOn, IsCardinalCompleteBooleanIdealOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

theorem isSigmaCompleteBooleanFilterOn_iff_cardinalComplete_omega_one {F B j m c z o : V} :
    IsSigmaCompleteBooleanFilterOn F B j m c z o ↔
      IsCardinalCompleteBooleanFilterOn F B j m c z o (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteBooleanFilterOn, IsCardinalCompleteBooleanFilterOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

end LO.FirstOrder.SetTheory
