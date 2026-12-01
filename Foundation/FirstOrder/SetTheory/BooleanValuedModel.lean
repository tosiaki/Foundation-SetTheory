module

public import Foundation.FirstOrder.SetTheory.BooleanCompleteness

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Boolean-Valued Structures and Formula Valuation in Pure Z

Given a complete Boolean algebra `(B, j, m, c, z, o)` and a domain set `M` equipped with internal
functions `eqV, memV ∈ B ^ (M ×ˢ M)` satisfying the four Boolean-valued equality and congruence
axioms (reflexivity, symmetry, transitivity with meet `m`, and congruence of `memV` under `eqV`
with meet `m`), we define the Boolean truth value `booleanVal B j m c z o M eqV memV e ε φ ∈ B`
for every first-order formula `φ : Semiformula ℒₛₑₜ ξ n` and assignment into `M`.

Key features:
- Works in pure `Z` (`[V ⊧ₘ* 𝗭]`), choice-free and without Replacement: at each quantifier step
  we prove first-order definability of the value graph so that the set of instance values
  `{⟦φ(x, e)⟧ | x ∈ M} ⊆ B` exists by Separation on `B`.
- Establishes the exact connective laws (`∼`, `⋏`, `⋎`, `➝`, `⭤`), quantifier join/meet
  characterizations, and full rewriting compatibility (`booleanVal_rew`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-! ### Additional Boolean Algebra Order & Connective Laws -/

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem compl_zero : c ‘ z = o :=
  (h.compl_unique h.zero_mem h.one_mem (h.join_one h.zero_mem) (h.meet_one h.zero_mem)).symm

theorem compl_one : c ‘ o = z :=
  (h.compl_unique h.one_mem h.zero_mem (h.join_zero h.one_mem) (h.meet_zero h.one_mem)).symm

theorem meet_eq_one_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    m ‘ ⟨a, b⟩ₖ = o ↔ a = o ∧ b = o := by
  constructor
  · intro hEq
    refine ⟨h.order_antisymm ha h.one_mem (h.le_one ha) ?_,
      h.order_antisymm hb h.one_mem (h.le_one hb) ?_⟩
    · exact hEq ▸ h.meet_le_left ha hb
    · exact hEq ▸ h.meet_le_right ha hb
  · rintro ⟨rfl, rfl⟩
    exact h.meet_self h.one_mem

theorem join_eq_zero_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    j ‘ ⟨a, b⟩ₖ = z ↔ a = z ∧ b = z :=
  h.dual.meet_eq_one_iff ha hb

theorem join_mono {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ B) (ha₂ : a₂ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (ha : ⟨a₁, a₂⟩ₖ ∈ booleanOrder B m c z) (hb : ⟨b₁, b₂⟩ₖ ∈ booleanOrder B m c z) :
    ⟨j ‘ ⟨a₁, b₁⟩ₖ, j ‘ ⟨a₂, b₂⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.join_le ha₁ hb₁ (h.join_mem ha₂ hb₂)
    (h.order_trans ha₁ ha₂ (h.join_mem ha₂ hb₂) ha (h.le_join_left ha₂ hb₂))
    (h.order_trans hb₁ hb₂ (h.join_mem ha₂ hb₂) hb (h.le_join_right ha₂ hb₂))

theorem meet_mono {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ B) (ha₂ : a₂ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (ha : ⟨a₁, a₂⟩ₖ ∈ booleanOrder B m c z) (hb : ⟨b₁, b₂⟩ₖ ∈ booleanOrder B m c z) :
    ⟨m ‘ ⟨a₁, b₁⟩ₖ, m ‘ ⟨a₂, b₂⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.le_meet ha₂ hb₂ (h.meet_mem ha₁ hb₁)
    (h.order_trans (h.meet_mem ha₁ hb₁) ha₁ ha₂ (h.meet_le_left ha₁ hb₁) ha)
    (h.order_trans (h.meet_mem ha₁ hb₁) hb₁ hb₂ (h.meet_le_right ha₁ hb₁) hb)

theorem compl_le_compl_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨c ‘ b, c ‘ a⟩ₖ ∈ booleanOrder B m c z ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  simp only [mem_booleanOrder, ha, hb, h.compl_mem ha, h.compl_mem hb, true_and, booleanDifference]
  rw [h.compl_involutive ha, h.meet_comm (h.compl_mem hb) ha]

/-- Boolean implication `c ‘ a ⊔ b` equals `o` if and only if `a ≤_B b`. -/
theorem join_compl_eq_one_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    j ‘ ⟨c ‘ a, b⟩ₖ = o ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  simp only [mem_booleanOrder, ha, hb, true_and, booleanDifference]
  constructor
  · intro hEq
    have hC : c ‘ (j ‘ ⟨c ‘ a, b⟩ₖ) = c ‘ o := congrArg (value c) hEq
    rw [h.deMorgan_join (h.compl_mem ha) hb, h.compl_involutive ha, h.compl_one] at hC
    exact hC
  · intro hZero
    have hC : c ‘ (m ‘ ⟨a, c ‘ b⟩ₖ) = c ‘ z := congrArg (value c) hZero
    rw [h.deMorgan_meet ha (h.compl_mem hb), h.compl_involutive hb, h.compl_zero] at hC
    exact hC

/-- `c ‘ a ≤_B b` if and only if `a ⊔ b = o`. -/
theorem compl_le_iff_join_eq_one {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨c ‘ a, b⟩ₖ ∈ booleanOrder B m c z ↔ j ‘ ⟨a, b⟩ₖ = o := by
  rw [← h.join_compl_eq_one_iff (h.compl_mem ha) hb, h.compl_involutive ha]

/-- Boolean biconditional `(c ‘ a ⊔ b) ⊓ (c ‘ b ⊔ a)` equals `o` if and only if `a = b`. -/
theorem biconditional_eq_one_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    m ‘ ⟨j ‘ ⟨c ‘ a, b⟩ₖ, j ‘ ⟨c ‘ b, a⟩ₖ⟩ₖ = o ↔ a = b := by
  rw [h.meet_eq_one_iff (h.join_mem (h.compl_mem ha) hb) (h.join_mem (h.compl_mem hb) ha),
    h.join_compl_eq_one_iff ha hb, h.join_compl_eq_one_iff hb ha]
  exact ⟨fun ⟨hab, hba⟩ ↦ h.order_antisymm ha hb hab hba,
    fun hEq ↦ hEq ▸ ⟨h.order_refl ha, h.order_refl ha⟩⟩

theorem eq_one_of_one_le {a : V} (ha : a ∈ B) (hLe : ⟨o, a⟩ₖ ∈ booleanOrder B m c z) : a = o :=
  h.order_antisymm ha h.one_mem (h.le_one ha) hLe

end IsBooleanAlgebraOn

/-! ### Boolean Family Joins and Meets -/

/-- `b` is the least upper bound in `B` of the family `{f x | x ∈ M}`. -/
def IsBooleanFamilyJoin (B m c z M : V) (f : V → V) (b : V) : Prop :=
  b ∈ B ∧
  (∀ x ∈ M, ⟨f x, b⟩ₖ ∈ booleanOrder B m c z) ∧
  ∀ d ∈ B, (∀ x ∈ M, ⟨f x, d⟩ₖ ∈ booleanOrder B m c z) → ⟨b, d⟩ₖ ∈ booleanOrder B m c z

/-- `b` is the greatest lower bound in `B` of the family `{f x | x ∈ M}`. -/
def IsBooleanFamilyMeet (B m c z M : V) (f : V → V) (b : V) : Prop :=
  b ∈ B ∧
  (∀ x ∈ M, ⟨b, f x⟩ₖ ∈ booleanOrder B m c z) ∧
  ∀ d ∈ B, (∀ x ∈ M, ⟨d, f x⟩ₖ ∈ booleanOrder B m c z) → ⟨d, b⟩ₖ ∈ booleanOrder B m c z

/-- The unique least upper bound in `B` of `{f x | x ∈ M}` (when it exists). -/
noncomputable def booleanFamilyJoin (B m c z M : V) (f : V → V) : V :=
  Classical.epsilon (IsBooleanFamilyJoin B m c z M f)

/-- The unique greatest lower bound in `B` of `{f x | x ∈ M}` (when it exists). -/
noncomputable def booleanFamilyMeet (B m c z M : V) (f : V → V) : V :=
  Classical.epsilon (IsBooleanFamilyMeet B m c z M f)

theorem isBooleanFamilyJoin_of_isBooleanJoin {B m c z M H b : V} {f : V → V}
    (hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = f x)
    (hb : IsBooleanJoin B m c z H b) :
    IsBooleanFamilyJoin B m c z M f b := by
  refine ⟨hb.1.1, ?_, ?_⟩
  · intro x hx
    exact hb.1.2 (f x) ((hH (f x)).mpr ⟨x, hx, rfl⟩)
  · intro d hd hBound
    apply hb.2 d
    refine ⟨hd, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hH y).mp hy
    exact hBound x hx

theorem isBooleanFamilyMeet_of_isBooleanMeet {B m c z M H b : V} {f : V → V}
    (hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = f x)
    (hb : IsBooleanMeet B m c z H b) :
    IsBooleanFamilyMeet B m c z M f b := by
  refine ⟨hb.1.1, ?_, ?_⟩
  · intro x hx
    exact hb.1.2 (f x) ((hH (f x)).mpr ⟨x, hx, rfl⟩)
  · intro d hd hBound
    apply hb.2 d
    refine ⟨hd, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hH y).mp hy
    exact hBound x hx

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem isBooleanFamilyJoin_unique {M : V} {f : V → V} {b₁ b₂ : V}
    (hb₁ : IsBooleanFamilyJoin B m c z M f b₁) (hb₂ : IsBooleanFamilyJoin B m c z M f b₂) :
    b₁ = b₂ :=
  h.order_antisymm hb₁.1 hb₂.1 (hb₁.2.2 b₂ hb₂.1 hb₂.2.1) (hb₂.2.2 b₁ hb₁.1 hb₁.2.1)

theorem isBooleanFamilyMeet_unique {M : V} {f : V → V} {b₁ b₂ : V}
    (hb₁ : IsBooleanFamilyMeet B m c z M f b₁) (hb₂ : IsBooleanFamilyMeet B m c z M f b₂) :
    b₁ = b₂ :=
  h.order_antisymm hb₁.1 hb₂.1 (hb₂.2.2 b₁ hb₁.1 hb₁.2.1) (hb₁.2.2 b₂ hb₂.1 hb₂.2.1)

theorem booleanFamilyJoin_eq_of {M : V} {f : V → V} {b : V}
    (hb : IsBooleanFamilyJoin B m c z M f b) :
    booleanFamilyJoin B m c z M f = b :=
  h.isBooleanFamilyJoin_unique (Classical.epsilon_spec ⟨b, hb⟩) hb

theorem booleanFamilyMeet_eq_of {M : V} {f : V → V} {b : V}
    (hb : IsBooleanFamilyMeet B m c z M f b) :
    booleanFamilyMeet B m c z M f = b :=
  h.isBooleanFamilyMeet_unique (Classical.epsilon_spec ⟨b, hb⟩) hb

/-- Infinite De Morgan law: the complement of a family join is the family meet of complements. -/
theorem isBooleanFamilyJoin_compl_iff {M : V} {f : V → V} {b : V}
    (hf : ∀ x ∈ M, f x ∈ B) (hb : b ∈ B) :
    IsBooleanFamilyJoin B m c z M f b ↔
      IsBooleanFamilyMeet B m c z M (fun x ↦ c ‘ (f x)) (c ‘ b) := by
  constructor
  · intro hJ
    refine ⟨h.compl_mem hb, ?_, ?_⟩
    · intro x hx
      exact (h.compl_le_compl_iff (hf x hx) hb).mpr (hJ.2.1 x hx)
    · intro d hd hLow
      have hcd : c ‘ d ∈ B := h.compl_mem hd
      have hUb : ∀ x ∈ M, ⟨f x, c ‘ d⟩ₖ ∈ booleanOrder B m c z := by
        intro x hx
        have hxLe := (h.compl_le_compl_iff hd (h.compl_mem (hf x hx))).mpr (hLow x hx)
        rwa [h.compl_involutive (hf x hx)] at hxLe
      have hbLe := hJ.2.2 (c ‘ d) hcd hUb
      have hOut := (h.compl_le_compl_iff hb hcd).mpr hbLe
      rwa [h.compl_involutive hd] at hOut
  · intro hM
    refine ⟨hb, ?_, ?_⟩
    · intro x hx
      exact (h.compl_le_compl_iff (hf x hx) hb).mp (hM.2.1 x hx)
    · intro d hd hUb
      have hcd : c ‘ d ∈ B := h.compl_mem hd
      have hLow : ∀ x ∈ M, ⟨c ‘ d, c ‘ (f x)⟩ₖ ∈ booleanOrder B m c z := fun x hx ↦
        (h.compl_le_compl_iff (hf x hx) hd).mpr (hUb x hx)
      exact (h.compl_le_compl_iff hb hd).mp (hM.2.2 (c ‘ d) hcd hLow)

/-- Dual infinite De Morgan law: the complement of a family meet is the family join of complements. -/
theorem isBooleanFamilyMeet_compl_iff {M : V} {f : V → V} {b : V}
    (hf : ∀ x ∈ M, f x ∈ B) (hb : b ∈ B) :
    IsBooleanFamilyMeet B m c z M f b ↔
      IsBooleanFamilyJoin B m c z M (fun x ↦ c ‘ (f x)) (c ‘ b) := by
  have h1 := h.isBooleanFamilyJoin_compl_iff (M := M) (f := fun x ↦ c ‘ (f x)) (b := c ‘ b)
    (fun x hx ↦ h.compl_mem (hf x hx)) (h.compl_mem hb)
  rw [h.compl_involutive hb] at h1
  have hEq : IsBooleanFamilyMeet B m c z M (fun x ↦ c ‘ (c ‘ (f x))) b ↔
      IsBooleanFamilyMeet B m c z M f b := by
    simp only [IsBooleanFamilyMeet]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact forall₂_congr fun x hx ↦ by rw [h.compl_involutive (hf x hx)]
    · exact forall₂_congr fun d _ ↦ imp_congr_left
        (forall₂_congr fun x hx ↦ by rw [h.compl_involutive (hf x hx)])
  exact (hEq.symm.trans h1.symm)

theorem isBooleanFamilyJoin_empty {f : V → V} : IsBooleanFamilyJoin B m c z ∅ f z :=
  ⟨h.zero_mem, fun _ hx ↦ False.elim (not_mem_empty hx), fun _ hd _ ↦ h.zero_le hd⟩

theorem isBooleanFamilyMeet_empty {f : V → V} : IsBooleanFamilyMeet B m c z ∅ f o :=
  ⟨h.one_mem, fun _ hx ↦ False.elim (not_mem_empty hx), fun _ hd _ ↦ h.le_one hd⟩

end IsBooleanAlgebraOn

/-! ### Boolean-Valued Structures -/

/-- A Boolean-valued set-theoretic structure `(M, eqV, memV)` over a complete Boolean algebra
`(B, j, m, c, z, o)`: `eqV, memV ∈ B ^ (M ×ˢ M)` satisfy Boolean reflexivity, symmetry,
transitivity (with meet `m`), and congruence of `memV` with respect to `eqV` (with meet `m`). -/
def IsBooleanValuedStructureOn (B j m c z o M eqV memV : V) : Prop :=
  IsCompleteBooleanAlgebraOn B j m c z o ∧
  eqV ∈ B ^ (M ×ˢ M) ∧
  memV ∈ B ^ (M ×ˢ M) ∧
  (∀ x ∈ M, eqV ‘ ⟨x, x⟩ₖ = o) ∧
  (∀ x ∈ M, ∀ y ∈ M, eqV ‘ ⟨x, y⟩ₖ = eqV ‘ ⟨y, x⟩ₖ) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∀ w ∈ M,
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, w⟩ₖ⟩ₖ, eqV ‘ ⟨x, w⟩ₖ⟩ₖ ∈ booleanOrder B m c z) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∀ x' ∈ M, ∀ y' ∈ M,
    ⟨m ‘ ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      memV ‘ ⟨x', y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z)

namespace IsBooleanValuedStructureOn
variable {B j m c z o M eqV memV : V} (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
include h

theorem isComplete : IsCompleteBooleanAlgebraOn B j m c z o := h.1
theorem isBoolean : IsBooleanAlgebraOn B j m c z o := h.1.1
theorem eqFun : eqV ∈ B ^ (M ×ˢ M) := h.2.1
theorem memFun : memV ∈ B ^ (M ×ˢ M) := h.2.2.1

theorem eqVal_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : eqV ‘ ⟨x, y⟩ₖ ∈ B :=
  range_subset_of_mem_function h.eqFun _ (value_mem_range h.eqFun (kpair_mem_iff.mpr ⟨hx, hy⟩))

theorem memVal_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : memV ‘ ⟨x, y⟩ₖ ∈ B :=
  range_subset_of_mem_function h.memFun _ (value_mem_range h.memFun (kpair_mem_iff.mpr ⟨hx, hy⟩))

theorem eqVal_refl {x : V} (hx : x ∈ M) : eqV ‘ ⟨x, x⟩ₖ = o := h.2.2.2.1 x hx

theorem eqVal_symm {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    eqV ‘ ⟨x, y⟩ₖ = eqV ‘ ⟨y, x⟩ₖ := h.2.2.2.2.1 x hx y hy

theorem eqVal_trans {x y w : V} (hx : x ∈ M) (hy : y ∈ M) (hw : w ∈ M) :
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, w⟩ₖ⟩ₖ, eqV ‘ ⟨x, w⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.2.2.2.2.2.1 x hx y hy w hw

theorem memVal_congr {x y x' y' : V} (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) (hy' : y' ∈ M) :
    ⟨m ‘ ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      memV ‘ ⟨x', y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.2.2.2.2.2.2 x hx y hy x' hx' y' hy'

/-- Equality itself is congruent with respect to `eqV`. -/
theorem eqVal_congr {x y x' y' : V} (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) (hy' : y' ∈ M) :
    ⟨m ‘ ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      eqV ‘ ⟨x', y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  have hxy := h.eqVal_mem hx hy
  have hx'x := h.eqVal_mem hx' hx
  have hy'y := h.eqVal_mem hy' hy
  have hyy' := h.eqVal_mem hy hy'
  have hx'y := h.eqVal_mem hx' hy
  have h1 : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨x', y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    rw [hB.meet_comm hxy hx'x]
    exact h.eqVal_trans hx' hx hy
  have h2 : ⟨m ‘ ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      m ‘ ⟨eqV ‘ ⟨x', y⟩ₖ, eqV ‘ ⟨y, y'⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    rw [h.eqVal_symm hy' hy]
    exact hB.meet_mono (hB.meet_mem hxy hx'x) hx'y hyy' hyy' h1 (hB.order_refl hyy')
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hxy hx'x) hy'y) (hB.meet_mem hx'y hyy')
    (h.eqVal_mem hx' hy') h2 (h.eqVal_trans hx' hy hy')

/-- Right-side substitution into `memV`: `memV(x, y) ⊓ eqV(y, y') ≤_B memV(x, y')`. -/
theorem memVal_congr_right {x y y' : V} (hx : x ∈ M) (hy : y ∈ M) (hy' : y' ∈ M) :
    ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, y'⟩ₖ⟩ₖ, memV ‘ ⟨x, y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  have h1 := h.memVal_congr hx hy hx hy'
  rw [h.eqVal_refl hx, hB.meet_one (h.memVal_mem hx hy), h.eqVal_symm hy' hy] at h1
  exact h1

/-- Left-side substitution into `memV`: `memV(x, y) ⊓ eqV(x, x') ≤_B memV(x', y)`. -/
theorem memVal_congr_left {x y x' : V} (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) :
    ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x, x'⟩ₖ⟩ₖ, memV ‘ ⟨x', y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  have h1 := h.memVal_congr hx hy hx' hy
  rw [h.eqVal_refl hy, hB.meet_one (hB.meet_mem (h.memVal_mem hx hy) (h.eqVal_mem hx' hx)),
    h.eqVal_symm hx' hx] at h1
  exact h1

end IsBooleanValuedStructureOn

/-! ### Boolean Valuation of First-Order Formulas -/

/-- The Boolean truth value `⟦φ⟧` of a first-order formula `φ : Semiformula ℒₛₑₜ ξ n` in a
Boolean-valued structure `(B, j, m, c, z, o, M, eqV, memV)` under assignments `e : Fin n → V`
and `ε : ξ → V`. -/
noncomputable def booleanVal {ξ : Type*} {n : ℕ}
    (B j m c z o M eqV memV : V)
    (e : Fin n → V) (ε : ξ → V) : Semiformula ℒₛₑₜ ξ n → V
  | ⊤ => o
  | ⊥ => z
  | .rel r v =>
    match r with
    | Language.Set.Rel.eq => eqV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ
    | Language.Set.Rel.mem => memV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ
  | .nrel r v =>
    match r with
    | Language.Set.Rel.eq => c ‘ (eqV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ)
    | Language.Set.Rel.mem => c ‘ (memV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ)
  | φ ⋏ ψ =>
    m ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ, booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ
  | φ ⋎ ψ =>
    j ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ, booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ
  | ∀⁰ φ =>
    booleanFamilyMeet B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
  | ∃⁰ φ =>
    booleanFamilyJoin B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)

/-- The Boolean truth value of a closed sentence `σ : Sentence ℒₛₑₜ`. -/
noncomputable abbrev booleanValSentence (B j m c z o M eqV memV : V) (σ : Sentence ℒₛₑₜ) : V :=
  booleanVal B j m c z o M eqV memV ![] Empty.elim σ

/-- A sentence holds in a Boolean-valued structure when its Boolean value is `o`. -/
def BooleanModelsSentence (B j m c z o M eqV memV : V) (σ : Sentence ℒₛₑₜ) : Prop :=
  booleanValSentence B j m c z o M eqV memV σ = o

/-- A theory holds in a Boolean-valued structure when every sentence in it evaluates to `o`. -/
def BooleanModelsTheory (B j m c z o M eqV memV : V) (T : Theory ℒₛₑₜ) : Prop :=
  ∀ σ ∈ T, BooleanModelsSentence B j m c z o M eqV memV σ

section BasicEquations
variable {B j m c z o M eqV memV : V} {ξ : Type*} {n : ℕ}

@[simp] theorem booleanVal_verum (e : Fin n → V) (ε : ξ → V) :
    booleanVal B j m c z o M eqV memV e ε ⊤ = o := rfl

@[simp] theorem booleanVal_falsum (e : Fin n → V) (ε : ξ → V) :
    booleanVal B j m c z o M eqV memV e ε ⊥ = z := rfl

@[simp] theorem booleanVal_rel_eq (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.rel Language.Set.Rel.eq v) =
      eqV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ := rfl

@[simp] theorem booleanVal_rel_mem (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.rel Language.Set.Rel.mem v) =
      memV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ := rfl

@[simp] theorem booleanVal_nrel_eq (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.nrel Language.Set.Rel.eq v) =
      c ‘ (eqV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ) := rfl

@[simp] theorem booleanVal_nrel_mem (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.nrel Language.Set.Rel.mem v) =
      c ‘ (memV ‘ ⟨(v 0).valm V e ε, (v 1).valm V e ε⟩ₖ) := rfl

@[simp] theorem booleanVal_and (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⋏ ψ) =
      m ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ,
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ := rfl

@[simp] theorem booleanVal_or (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⋎ ψ) =
      j ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ,
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ := rfl

@[simp] theorem booleanVal_all (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV e ε (∀⁰ φ) =
      booleanFamilyMeet B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) := rfl

@[simp] theorem booleanVal_exs (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV e ε (∃⁰ φ) =
      booleanFamilyJoin B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) := rfl

/-- Syntactic rewriting commutes with Boolean valuation. -/
theorem booleanVal_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (e₂ : Fin n₂ → V) (ε₂ : ξ₂ → V)
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    booleanVal B j m c z o M eqV memV e₂ ε₂ (ω ▹ φ) =
    booleanVal B j m c z o M eqV memV
      (Semiterm.valm V e₂ ε₂ ∘ ω ∘ Semiterm.bvar)
      (Semiterm.valm V e₂ ε₂ ∘ ω ∘ Semiterm.fvar) φ := by
  match φ with
  | ⊤ => rfl
  | ⊥ => rfl
  | .rel r v =>
    cases r <;> simp [Semiformula.rew_rel, Semiterm.val_rew]
  | .nrel r v =>
    cases r <;> simp [Semiformula.rew_nrel, Semiterm.val_rew]
  | φ ⋏ ψ =>
    simp only [LogicalConnective.HomClass.map_and, booleanVal_and,
      booleanVal_rew e₂ ε₂ ω φ, booleanVal_rew e₂ ε₂ ω ψ]
  | φ ⋎ ψ =>
    simp only [LogicalConnective.HomClass.map_or, booleanVal_or,
      booleanVal_rew e₂ ε₂ ω φ, booleanVal_rew e₂ ε₂ ω ψ]
  | ∀⁰ φ =>
    simp only [Rewriting.app_all, booleanVal_all]
    congr 1
    funext x
    rw [booleanVal_rew (x :> e₂) ε₂ ω.q φ]
    congr 1
    · funext i
      cases i using Fin.cases <;> simp [Function.comp_def]
    · funext a
      simp [Function.comp_def]
  | ∃⁰ φ =>
    simp only [Rewriting.app_exs, booleanVal_exs]
    congr 1
    funext x
    rw [booleanVal_rew (x :> e₂) ε₂ ω.q φ]
    congr 1
    · funext i
      cases i using Fin.cases <;> simp [Function.comp_def]
    · funext a
      simp [Function.comp_def]

theorem booleanVal_substs {k : ℕ} (e : Fin n → V) (ε : ξ → V)
    (w : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ k) :
    booleanVal B j m c z o M eqV memV e ε (φ ⇜ w) =
    booleanVal B j m c z o M eqV memV (fun i ↦ (w i).valm V e ε) ε φ := by
  rw [booleanVal_rew]
  congr 1

theorem booleanVal_emb {ξ' : Type*} (e : Fin n → V) (ε : ξ' → V) (φ : Semisentence ℒₛₑₜ n) :
    booleanVal B j m c z o M eqV memV e ε (Rewriting.emb φ : Semiformula ℒₛₑₜ ξ' n) =
    booleanVal B j m c z o M eqV memV e Empty.elim φ := by
  rw [booleanVal_rew]
  congr 1
  · funext a
    exact Empty.elim a

theorem booleanVal_shift (e : Fin n → V) (ε : ℕ → V) (a : V) (φ : SyntacticSemiformula ℒₛₑₜ n) :
    booleanVal B j m c z o M eqV memV e (a :>ₙ ε) (Rewriting.shift φ) =
    booleanVal B j m c z o M eqV memV e ε φ := by
  rw [booleanVal_rew]
  congr 1

theorem booleanVal_free (e : Fin n → V) (ε : ℕ → V) (a : V)
    (φ : SyntacticSemiformula ℒₛₑₜ (n + 1)) :
    booleanVal B j m c z o M eqV memV e (a :>ₙ ε) (Rewriting.free φ) =
    booleanVal B j m c z o M eqV memV (e <: a) ε φ := by
  rw [booleanVal_rew]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => simp [Function.comp_def]
  | cast i => simp [Function.comp_def]

theorem booleanVal_free_zero (ε : ℕ → V) (a : V) (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    booleanVal B j m c z o M eqV memV ![] (a :>ₙ ε) (Rewriting.free φ) =
    booleanVal B j m c z o M eqV memV ![a] ε φ := by
  rw [booleanVal_free]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp

theorem booleanVal_subst_single (ε : ℕ → V) (t : SyntacticTerm ℒₛₑₜ)
    (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    booleanVal B j m c z o M eqV memV ![] ε (φ/[t]) =
    booleanVal B j m c z o M eqV memV ![t.valm V ![] ε] ε φ := by
  rw [booleanVal_substs]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp

theorem booleanVal_congr_fvars [DecidableEq ξ] {n : ℕ} {e : Fin n → V} {ε₁ ε₂ : ξ → V}
    {φ : Semiformula ℒₛₑₜ ξ n}
    (hEq : ∀ a, φ.FVar? a → ε₁ a = ε₂ a) :
    booleanVal B j m c z o M eqV memV e ε₁ φ =
    booleanVal B j m c z o M eqV memV e ε₂ φ := by
  match φ with
  | ⊤ => rfl
  | ⊥ => rfl
  | .rel r v =>
    cases r with
    | eq =>
      have hTerm (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_rel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_rel_eq, hTerm 0, hTerm 1]
    | mem =>
      have hTerm (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_rel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_rel_mem, hTerm 0, hTerm 1]
  | .nrel r v =>
    cases r with
    | eq =>
      have hTerm (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_nrel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_nrel_eq, hTerm 0, hTerm 1]
    | mem =>
      have hTerm (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_nrel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_nrel_mem, hTerm 0, hTerm 1]
  | φ ⋏ ψ =>
    simp only [booleanVal_and,
      booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simp [ha])),
      booleanVal_congr_fvars (φ := ψ) (fun a ha ↦ hEq a (by simp [ha]))]
  | φ ⋎ ψ =>
    simp only [booleanVal_or,
      booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simp [ha])),
      booleanVal_congr_fvars (φ := ψ) (fun a ha ↦ hEq a (by simp [ha]))]
  | ∀⁰ φ =>
    simp only [booleanVal_all]
    congr 1
    funext x
    exact booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simpa using ha))
  | ∃⁰ φ =>
    simp only [booleanVal_exs]
    congr 1
    funext x
    exact booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simpa using ha))

end BasicEquations

/-! ### Definability and Membership in Pure Z -/

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem semiterm_val_mem {ξ : Type*} {n : ℕ} {M : V}
    (t : Semiterm ℒₛₑₜ ξ n) {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M) :
    t.valm V e ε ∈ M := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem semiterm_val_definable {ξ : Type*} {n : ℕ} (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    Language.DefinableFunction ℒₛₑₜ (fun e : Fin n → V ↦ t.valm V e ε) := by
  cases t with
  | bvar i => exact Language.DefinableFunction.projection i
  | fvar a => exact Language.DefinableFunction.const (ε a)
  | func f _ => exact Empty.elim f

private theorem definable_binOp_graph {n : ℕ} {R₁ R₂ : (Fin (n + 1) → V) → Prop} (op : V)
    (hR₁ : Language.Definable ℒₛₑₜ R₁) (hR₂ : Language.Definable ℒₛₑₜ R₂) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      ∃ u : V, ∃ w : V, R₁ (u :> (v ·.succ)) ∧ R₂ (w :> (v ·.succ)) ∧ v 0 = op ‘ ⟨u, w⟩ₖ) := by
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.and
  · have hr := hR₁.retraction (1 :> fun i : Fin n ↦ i.succ.succ.succ)
    apply hr.of_iff
    intro x
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  · apply Language.Definable.and
    · have hr := hR₂.retraction (0 :> fun i : Fin n ↦ i.succ.succ.succ)
      apply hr.of_iff
      intro x
      apply iff_of_eq
      congr 1
      funext i
      cases i using Fin.cases <;> rfl
    · exact Language.DefinableRel.comp (P := Eq)
        (Language.DefinableFunction.projection (2 : Fin (n + 3)))
        (Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const op)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (1 : Fin (n + 3)))
            (Language.DefinableFunction.projection (0 : Fin (n + 3)))))

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem definable_image_pred {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (M : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-predicate[V] (fun y : V ↦ ∃ x : V, x ∈ M ∧ R (y :> x :> e)) := by
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const M)
      (Language.DefinableFunction.projection (0 : Fin 2))
  · let f : Fin (n + 2) → (Fin 2 → V) → V :=
      (fun w ↦ w 1) :> (fun w ↦ w 0) :> fun i _ ↦ e i
    have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (1 : Fin 2)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection (0 : Fin 2)
        | succ j => exact Language.DefinableFunction.const (e j)
    have hs := Language.Definable.substitution hR hf
    apply hs.of_iff
    intro w
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private theorem definable_familyUpperBound_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, v 0⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const B)
      (Language.DefinableFunction.projection (0 : Fin (n + 1)))
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction.const M)
        (Language.DefinableFunction.projection (0 : Fin (n + 2)))
    · apply Language.Definable.all
      apply Language.Definable.imp
      · have hr := hR.retraction (0 :> 1 :> fun i : Fin n ↦ i.succ.succ.succ)
        apply hr.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (0 : Fin (n + 3)))
            (Language.DefinableFunction.projection (2 : Fin (n + 3))))

private theorem definable_familyLowerBound_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨v 0, y⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const B)
      (Language.DefinableFunction.projection (0 : Fin (n + 1)))
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction.const M)
        (Language.DefinableFunction.projection (0 : Fin (n + 2)))
    · apply Language.Definable.all
      apply Language.Definable.imp
      · have hr := hR.retraction (0 :> 1 :> fun i : Fin n ↦ i.succ.succ.succ)
        apply hr.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (2 : Fin (n + 3)))
            (Language.DefinableFunction.projection (0 : Fin (n + 3))))

private theorem definable_familyJoin_graph {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      (v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, v 0⟩ₖ ∈ O) ∧
      ∀ d : V,
        (d ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, d⟩ₖ ∈ O) →
        ⟨v 0, d⟩ₖ ∈ O) := by
  have hUB := definable_familyUpperBound_rel B M O hR
  apply Language.Definable.and hUB
  apply Language.Definable.all
  apply Language.Definable.imp
  · have hr := hUB.retraction (0 :> fun i : Fin n ↦ i.succ.succ)
    apply hr.of_iff
    intro w
    apply iff_of_eq
    congr 1
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (1 : Fin (n + 2)))
        (Language.DefinableFunction.projection (0 : Fin (n + 2))))

private theorem definable_familyMeet_graph {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      (v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨v 0, y⟩ₖ ∈ O) ∧
      ∀ d : V,
        (d ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨d, y⟩ₖ ∈ O) →
        ⟨d, v 0⟩ₖ ∈ O) := by
  have hLB := definable_familyLowerBound_rel B M O hR
  apply Language.Definable.and hLB
  apply Language.Definable.all
  apply Language.Definable.imp
  · have hr := hLB.retraction (0 :> fun i : Fin n ↦ i.succ.succ)
    apply hr.of_iff
    intro w
    apply iff_of_eq
    congr 1
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (0 : Fin (n + 2)))
        (Language.DefinableFunction.projection (1 : Fin (n + 2))))

namespace IsBooleanValuedStructureOn
variable {B j m c z o M eqV memV : V} (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
include h

/-- Core well-definedness & definability theorem (pure `Z`): for every formula `φ` and parameter
assignment `ε : ξ → M`, `booleanVal` always lands in `B` on `M`-tuples and its graph on `M`-tuples
is first-order definable over `V`. -/
theorem booleanVal_mem_and_definable {ξ : Type*} {n : ℕ}
    (ε : ξ → V) (hε : ∀ a, ε a ∈ M) (φ : Semiformula ℒₛₑₜ ξ n) :
    (∀ e : Fin n → V, (∀ i, e i ∈ M) → booleanVal B j m c z o M eqV memV e ε φ ∈ B) ∧
    ∃ R : (Fin (n + 1) → V) → Prop,
      Language.Definable ℒₛₑₜ R ∧
      ∀ (e : Fin n → V), (∀ i, e i ∈ M) →
        ∀ b : V, R (b :> e) ↔ b = booleanVal B j m c z o M eqV memV e ε φ := by
  have hB := h.isBoolean
  induction φ with
  | verum =>
    refine ⟨fun _ _ ↦ hB.one_mem, fun v ↦ v 0 = o,
      Language.DefinableFunction.const o, fun _ _ _ ↦ Iff.rfl⟩
  | falsum =>
    refine ⟨fun _ _ ↦ hB.zero_mem, fun v ↦ v 0 = z,
      Language.DefinableFunction.const z, fun _ _ _ ↦ Iff.rfl⟩
  | rel r v =>
    cases r with
    | eq =>
      refine ⟨fun e he ↦ h.eqVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const eqV)
          (Language.DefinableFunction₂.comp (F := kpair)
            (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1))),
        fun _ _ _ ↦ Iff.rfl⟩
    | mem =>
      refine ⟨fun e he ↦ h.memVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const memV)
          (Language.DefinableFunction₂.comp (F := kpair)
            (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1))),
        fun _ _ _ ↦ Iff.rfl⟩
  | nrel r v =>
    cases r with
    | eq =>
      refine ⟨fun e he ↦ hB.compl_mem
          (h.eqVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε)),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const c)
          (Language.DefinableFunction₂.comp (F := value)
            (Language.DefinableFunction.const eqV)
            (Language.DefinableFunction₂.comp (F := kpair)
              (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1)))),
        fun _ _ _ ↦ Iff.rfl⟩
    | mem =>
      refine ⟨fun e he ↦ hB.compl_mem
          (h.memVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε)),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const c)
          (Language.DefinableFunction₂.comp (F := value)
            (Language.DefinableFunction.const memV)
            (Language.DefinableFunction₂.comp (F := kpair)
              (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1)))),
        fun _ _ _ ↦ Iff.rfl⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ihφ
    obtain ⟨hMemψ, Rψ, hDefψ, hSpecψ⟩ := ihψ
    refine ⟨fun e he ↦ hB.meet_mem (hMemφ e he) (hMemψ e he),
      _, definable_binOp_graph m hDefφ hDefψ, ?_⟩
    intro e he b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨u, w, hu, hw, rfl⟩
      rw [(hSpecφ e he u).mp hu, (hSpecψ e he w).mp hw]
      rfl
    · rintro rfl
      exact ⟨_, _, (hSpecφ e he _).mpr rfl, (hSpecψ e he _).mpr rfl, rfl⟩
  | or φ ψ ihφ ihψ =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ihφ
    obtain ⟨hMemψ, Rψ, hDefψ, hSpecψ⟩ := ihψ
    refine ⟨fun e he ↦ hB.join_mem (hMemφ e he) (hMemψ e he),
      _, definable_binOp_graph j hDefφ hDefψ, ?_⟩
    intro e he b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨u, w, hu, hw, rfl⟩
      rw [(hSpecφ e he u).mp hu, (hSpecψ e he w).mp hw]
      rfl
    · rintro rfl
      exact ⟨_, _, (hSpecφ e he _).mpr rfl, (hSpecψ e he _).mpr rfl, rfl⟩
  | all φ ih =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ih
    have hMeetExists : ∀ (e : Fin _ → V), (∀ i, e i ∈ M) →
        IsBooleanFamilyMeet B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
          (booleanVal B j m c z o M eqV memV e ε (∀⁰ φ)) := by
      intro e he
      let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
        (definable_image_pred M e hDefφ)
      have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
        intro y
        simp only [H, mem_sep_iff]
        constructor
        · rintro ⟨_, x, hx, hRxy⟩
          exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
            (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
      obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).2
      have hFam := isBooleanFamilyMeet_of_isBooleanMeet hH hb₀
      rw [booleanVal_all, hB.booleanFamilyMeet_eq_of hFam]
      exact hFam
    refine ⟨fun e he ↦ (hMeetExists e he).1,
      _, definable_familyMeet_graph B M (booleanOrder B m c z) hDefφ, ?_⟩
    intro e he b
    have hEqLB (d : V) :
        (∀ x : V, x ∈ M → ∀ y : V, Rφ (y :> x :> e) → ⟨d, y⟩ₖ ∈ booleanOrder B m c z) ↔
        (∀ x ∈ M, ⟨d, booleanVal B j m c z o M eqV memV (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z) := by
      constructor
      · intro hAll x hx
        exact hAll x hx _ ((hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl)
      · intro hAll x hx y hy
        rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hy]
        exact hAll x hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨hbB, hLB⟩, hGreat⟩
      have hFam : IsBooleanFamilyMeet B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) b :=
        ⟨hbB, (hEqLB b).mp hLB, fun d hd hD ↦ hGreat d ⟨hd, (hEqLB d).mpr hD⟩⟩
      exact hB.isBooleanFamilyMeet_unique hFam (hMeetExists e he)
    · rintro rfl
      have hM := hMeetExists e he
      exact ⟨⟨hM.1, (hEqLB _).mpr hM.2.1⟩, fun d ⟨hd, hD⟩ ↦ hM.2.2 d hd ((hEqLB d).mp hD)⟩
  | exs φ ih =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ih
    have hJoinExists : ∀ (e : Fin _ → V), (∀ i, e i ∈ M) →
        IsBooleanFamilyJoin B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
          (booleanVal B j m c z o M eqV memV e ε (∃⁰ φ)) := by
      intro e he
      let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
        (definable_image_pred M e hDefφ)
      have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
        intro y
        simp only [H, mem_sep_iff]
        constructor
        · rintro ⟨_, x, hx, hRxy⟩
          exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
            (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
      obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).1
      have hFam := isBooleanFamilyJoin_of_isBooleanJoin hH hb₀
      rw [booleanVal_exs, hB.booleanFamilyJoin_eq_of hFam]
      exact hFam
    refine ⟨fun e he ↦ (hJoinExists e he).1,
      _, definable_familyJoin_graph B M (booleanOrder B m c z) hDefφ, ?_⟩
    intro e he b
    have hEqUB (d : V) :
        (∀ x : V, x ∈ M → ∀ y : V, Rφ (y :> x :> e) → ⟨y, d⟩ₖ ∈ booleanOrder B m c z) ↔
        (∀ x ∈ M, ⟨booleanVal B j m c z o M eqV memV (x :> e) ε φ, d⟩ₖ ∈ booleanOrder B m c z) := by
      constructor
      · intro hAll x hx
        exact hAll x hx _ ((hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl)
      · intro hAll x hx y hy
        rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hy]
        exact hAll x hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨hbB, hUB⟩, hLeast⟩
      have hFam : IsBooleanFamilyJoin B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) b :=
        ⟨hbB, (hEqUB b).mp hUB, fun d hd hD ↦ hLeast d ⟨hd, (hEqUB d).mpr hD⟩⟩
      exact hB.isBooleanFamilyJoin_unique hFam (hJoinExists e he)
    · rintro rfl
      have hJ := hJoinExists e he
      exact ⟨⟨hJ.1, (hEqUB _).mpr hJ.2.1⟩, fun d ⟨hd, hD⟩ ↦ hJ.2.2 d hd ((hEqUB d).mp hD)⟩

theorem booleanVal_mem {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε φ ∈ B :=
  (h.booleanVal_mem_and_definable ε hε φ).1 e he

theorem booleanValSentence_mem (σ : Sentence ℒₛₑₜ) :
    booleanValSentence B j m c z o M eqV memV σ ∈ B :=
  h.booleanVal_mem (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) σ

/-- For `∃⁰ φ`, the Boolean value is the least upper bound of `{⟦φ(x, e)⟧ | x ∈ M}` in `B`,
realized as an internal subset `H ⊆ B`. -/
theorem booleanVal_exs_exists_joinSet {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ H : V, H ⊆ B ∧
      (∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ) ∧
      IsBooleanJoin B m c z H (booleanVal B j m c z o M eqV memV e ε (∃⁰ φ)) := by
  have hB := h.isBoolean
  obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := h.booleanVal_mem_and_definable ε hε φ
  let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
    (definable_image_pred M e hDefφ)
  have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
    intro y
    simp only [H, mem_sep_iff]
    constructor
    · rintro ⟨_, x, hx, hRxy⟩
      exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
        (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
  obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).1
  have hFam := isBooleanFamilyJoin_of_isBooleanJoin hH hb₀
  refine ⟨H, sep_subset, hH, ?_⟩
  rw [booleanVal_exs, hB.booleanFamilyJoin_eq_of hFam]
  exact hb₀

/-- For `∀⁰ φ`, the Boolean value is the greatest lower bound of `{⟦φ(x, e)⟧ | x ∈ M}` in `B`,
realized as an internal subset `H ⊆ B`. -/
theorem booleanVal_all_exists_meetSet {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ H : V, H ⊆ B ∧
      (∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ) ∧
      IsBooleanMeet B m c z H (booleanVal B j m c z o M eqV memV e ε (∀⁰ φ)) := by
  have hB := h.isBoolean
  obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := h.booleanVal_mem_and_definable ε hε φ
  let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
    (definable_image_pred M e hDefφ)
  have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
    intro y
    simp only [H, mem_sep_iff]
    constructor
    · rintro ⟨_, x, hx, hRxy⟩
      exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
        (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
  obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).2
  have hFam := isBooleanFamilyMeet_of_isBooleanMeet hH hb₀
  refine ⟨H, sep_subset, hH, ?_⟩
  rw [booleanVal_all, hB.booleanFamilyMeet_eq_of hFam]
  exact hb₀

theorem booleanVal_exs_isFamilyJoin {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    IsBooleanFamilyJoin B m c z M
      (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
      (booleanVal B j m c z o M eqV memV e ε (∃⁰ φ)) := by
  obtain ⟨_, _, hH, hJoin⟩ := h.booleanVal_exs_exists_joinSet he hε φ
  exact isBooleanFamilyJoin_of_isBooleanJoin hH hJoin

theorem booleanVal_all_isFamilyMeet {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    IsBooleanFamilyMeet B m c z M
      (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
      (booleanVal B j m c z o M eqV memV e ε (∀⁰ φ)) := by
  obtain ⟨_, _, hH, hMeet⟩ := h.booleanVal_all_exists_meetSet he hε φ
  exact isBooleanFamilyMeet_of_isBooleanMeet hH hMeet

/-! ### Negation, Implication, Biconditional, and Quantifier Laws -/

/-- Negation is mapped to Boolean complement on all formulas. -/
theorem booleanVal_neg {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (∼φ) =
      c ‘ (booleanVal B j m c z o M eqV memV e ε φ) := by
  have hB := h.isBoolean
  induction φ with
  | verum => exact hB.compl_one.symm
  | falsum => exact hB.compl_zero.symm
  | rel r v => cases r <;> rfl
  | nrel r v =>
    cases r with
    | eq =>
      exact (hB.compl_involutive
        (h.eqVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε))).symm
    | mem =>
      exact (hB.compl_involutive
        (h.memVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε))).symm
  | and φ ψ ihφ ihψ =>
    change j ‘ ⟨booleanVal B j m c z o M eqV memV e ε (∼φ),
                booleanVal B j m c z o M eqV memV e ε (∼ψ)⟩ₖ = _
    rw [ihφ he, ihψ he]
    exact (hB.deMorgan_meet (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)).symm
  | or φ ψ ihφ ihψ =>
    change m ‘ ⟨booleanVal B j m c z o M eqV memV e ε (∼φ),
                booleanVal B j m c z o M eqV memV e ε (∼ψ)⟩ₖ = _
    rw [ihφ he, ihψ he]
    exact (hB.deMorgan_join (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)).symm
  | all φ ih =>
    have hMeet := h.booleanVal_all_isFamilyMeet he hε φ
    have hJoinC := (hB.isBooleanFamilyMeet_compl_iff
      (fun x hx ↦ h.booleanVal_mem (fun i ↦ Fin.cases hx he i) hε φ) hMeet.1).mp hMeet
    have hJoinNeg : IsBooleanFamilyJoin B m c z M
        (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε (∼φ))
        (c ‘ (booleanVal B j m c z o M eqV memV e ε (∀⁰ φ))) := by
      refine ⟨hJoinC.1, fun x hx ↦ ?_, fun d hd hUb ↦ hJoinC.2.2 d hd (fun x hx ↦ ?_)⟩
      · dsimp only
        rw [ih (fun i ↦ Fin.cases hx he i)]
        exact hJoinC.2.1 x hx
      · dsimp only
        rw [← ih (fun i ↦ Fin.cases hx he i)]
        exact hUb x hx
    exact hB.booleanFamilyJoin_eq_of hJoinNeg
  | exs φ ih =>
    have hJoin := h.booleanVal_exs_isFamilyJoin he hε φ
    have hMeetC := (hB.isBooleanFamilyJoin_compl_iff
      (fun x hx ↦ h.booleanVal_mem (fun i ↦ Fin.cases hx he i) hε φ) hJoin.1).mp hJoin
    have hMeetNeg : IsBooleanFamilyMeet B m c z M
        (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε (∼φ))
        (c ‘ (booleanVal B j m c z o M eqV memV e ε (∃⁰ φ))) := by
      refine ⟨hMeetC.1, fun x hx ↦ ?_, fun d hd hLow ↦ hMeetC.2.2 d hd (fun x hx ↦ ?_)⟩
      · dsimp only
        rw [ih (fun i ↦ Fin.cases hx he i)]
        exact hMeetC.2.1 x hx
      · dsimp only
        rw [← ih (fun i ↦ Fin.cases hx he i)]
        exact hLow x hx
    exact hB.booleanFamilyMeet_eq_of hMeetNeg

theorem booleanVal_imp {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ➝ ψ) =
      j ‘ ⟨c ‘ (booleanVal B j m c z o M eqV memV e ε φ),
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ := by
  change j ‘ ⟨booleanVal B j m c z o M eqV memV e ε (∼φ),
              booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ = _
  rw [h.booleanVal_neg he hε φ]

theorem booleanVal_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⭤ ψ) =
      m ‘ ⟨j ‘ ⟨c ‘ (booleanVal B j m c z o M eqV memV e ε φ),
                booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ,
           j ‘ ⟨c ‘ (booleanVal B j m c z o M eqV memV e ε ψ),
                booleanVal B j m c z o M eqV memV e ε φ⟩ₖ⟩ₖ := by
  change m ‘ ⟨booleanVal B j m c z o M eqV memV e ε (φ ➝ ψ),
              booleanVal B j m c z o M eqV memV e ε (ψ ➝ φ)⟩ₖ = _
  rw [h.booleanVal_imp he hε φ ψ, h.booleanVal_imp he hε ψ φ]

/-- Implication `φ ➝ ψ` evaluates to `o` if and only if `⟦φ⟧ ≤_B ⟦ψ⟧`. -/
theorem booleanVal_imp_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ➝ ψ) = o ↔
      ⟨booleanVal B j m c z o M eqV memV e ε φ,
       booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ ∈ booleanOrder B m c z := by
  rw [h.booleanVal_imp he hε φ ψ]
  exact h.isBoolean.join_compl_eq_one_iff (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)

/-- Biconditional `φ ⭤ ψ` evaluates to `o` if and only if `⟦φ⟧ = ⟦ψ⟧`. -/
theorem booleanVal_iff_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⭤ ψ) = o ↔
      booleanVal B j m c z o M eqV memV e ε φ =
      booleanVal B j m c z o M eqV memV e ε ψ := by
  rw [h.booleanVal_iff he hε φ ψ]
  exact h.isBoolean.biconditional_eq_one_iff (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)

theorem booleanVal_and_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⋏ ψ) = o ↔
      booleanVal B j m c z o M eqV memV e ε φ = o ∧
      booleanVal B j m c z o M eqV memV e ε ψ = o :=
  h.isBoolean.meet_eq_one_iff (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)

theorem booleanVal_all_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV e ε (∀⁰ φ) = o ↔
      ∀ x ∈ M, booleanVal B j m c z o M eqV memV (x :> e) ε φ = o := by
  have hB := h.isBoolean
  have hMeet := h.booleanVal_all_isFamilyMeet he hε φ
  constructor
  · intro hAll x hx
    have hLe := hMeet.2.1 x hx
    rw [hAll] at hLe
    exact hB.eq_one_of_one_le (h.booleanVal_mem (fun i ↦ Fin.cases hx he i) hε φ) hLe
  · intro hInst
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro x hx
    dsimp only
    rw [hInst x hx]
    exact hB.order_refl hB.one_mem

theorem booleanVal_all_le_inst {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) {x : V} (hx : x ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV e ε (∀⁰ φ),
     booleanVal B j m c z o M eqV memV (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z :=
  (h.booleanVal_all_isFamilyMeet he hε φ).2.1 x hx

theorem booleanVal_inst_le_exs {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) {x : V} (hx : x ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV (x :> e) ε φ,
     booleanVal B j m c z o M eqV memV e ε (∃⁰ φ)⟩ₖ ∈ booleanOrder B m c z :=
  (h.booleanVal_exs_isFamilyJoin he hε φ).2.1 x hx

end IsBooleanValuedStructureOn

end LO.FirstOrder.SetTheory
