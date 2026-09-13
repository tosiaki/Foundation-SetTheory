module

public import Foundation.FirstOrder.SetTheory.BooleanDistributivity
public import Foundation.FirstOrder.SetTheory.BooleanOpenDense
public import Foundation.FirstOrder.SetTheory.BooleanDenseAntichain

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Intersection relative to the positive part of the algebra, including an empty index. -/
noncomputable def booleanOpenIntersection (D I B z : V) : V :=
  sep B (fun b ↦ b ≠ z ∧ ∀ i ∈ I, b ∈ D ‘ i) (by definability)

@[simp] theorem mem_booleanOpenIntersection {D I B z b : V} :
    b ∈ booleanOpenIntersection D I B z ↔ b ∈ B ∧ b ≠ z ∧ ∀ i ∈ I, b ∈ D ‘ i := mem_sep_iff

instance booleanOpenIntersection.definable : ℒₛₑₜ-function₄[V] booleanOpenIntersection := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H D I B z : V ↦
    ∀ b, b ∈ H ↔ b ∈ B ∧ b ≠ z ∧ ∀ i ∈ I, b ∈ D ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanOpenIntersection (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanOpenIntersection]

def BooleanOpenDenseIntersectionProperty (B m c z I : V) : Prop :=
  ∀ D ∈ (℘ B) ^ I, (∀ i ∈ I, IsOpenDenseBooleanSubset (D ‘ i) B m c z) →
    IsOpenDenseBooleanSubset (booleanOpenIntersection D I B z) B m c z

def BooleanPartitionRefinementProperty (B m c z o I : V) : Prop :=
  ∀ P ∈ (℘ B) ^ I, (∀ i ∈ I, IsBooleanPartitionOf (P ‘ i) B m c z o) →
    ∃ Q : V, IsBooleanPartitionOf Q B m c z o ∧
      ∀ i ∈ I, IsBooleanRefinement Q (P ‘ i) B m c z

/-- Positive downward closure; neither H nor its closure must be an antichain. -/
noncomputable def booleanDownwardClosure (H B m c z : V) : V :=
  sep B (fun b ↦ b ≠ z ∧ ∃ a ∈ H, ⟨b, a⟩ₖ ∈ booleanOrder B m c z) (by
    unfold booleanOrder booleanDifference
    definability)

@[simp] theorem mem_booleanDownwardClosure {H B m c z b : V} :
    b ∈ booleanDownwardClosure H B m c z ↔
      b ∈ B ∧ b ≠ z ∧ ∃ a ∈ H, ⟨b, a⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff

instance booleanDownwardClosure.definable : Language.DefinableFunction₅ ℒₛₑₜ (booleanDownwardClosure (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun D H B m c z : V ↦
      ∀ b, b ∈ D ↔ b ∈ B ∧ b ≠ z ∧ ∃ a ∈ H, ⟨b, a⟩ₖ ∈ booleanOrder B m c z) := by
    unfold booleanOrder booleanDifference
    definability
  apply hd.of_iff
  intro v
  change v 0 = booleanDownwardClosure (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_booleanDownwardClosure]

namespace IsBooleanAlgebraOn
variable {B j m c z o H s b : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem join_meets_nonzero (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s)
    (hb : b ∈ B) (hne : m ‘ ⟨s, b⟩ₖ ≠ z) : ∃ a ∈ H, m ‘ ⟨a, b⟩ₖ ≠ z := by
  by_contra hn
  have hall : ∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z := by
    intro a ha
    by_contra he
    exact hn ⟨a, ha, he⟩
  letI := h.carrierAlgebra
  let bb : {x : V // x ∈ B} := ⟨b, hb⟩
  have hle : ⟨s, c ‘ b⟩ₖ ∈ booleanOrder B m c z := hs.2 _ ⟨h.compl_mem hb, by
    intro a ha
    change (⟨a, hH a ha⟩ : {x : V // x ∈ B}) ≤ bbᶜ
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (Subtype.ext (hall a ha)))⟩
  have he : (⟨s, hs.1.1⟩ : {x : V // x ∈ B}) ⊓ bb = ⊥ :=
    disjoint_iff.mp (le_compl_iff_disjoint_right.mp hle)
  exact hne (congrArg Subtype.val he)

theorem dense_subset_join_one {D : V} (hD : IsDenseBooleanSubset D B m c z) :
    IsBooleanJoin B m c z D o := by
  refine ⟨⟨h.one_mem, fun a ha ↦ h.le_one (hD.1 a ha)⟩, ?_⟩
  intro d hd
  letI := h.carrierAlgebra
  let dd : {x : V // x ∈ B} := ⟨d, hd.1⟩
  have he : d = o := by
    by_contra hne
    have hcne : c ‘ d ≠ z := by
      intro he
      have hh : ddᶜ = ⊥ := Subtype.ext he
      have : dd = ⊤ := compl_eq_bot.mp hh
      exact hne (congrArg Subtype.val this)
    obtain ⟨a, ha, had⟩ := hD.2.2 _ (h.compl_mem hd.1) hcne
    have haz : a = z := by
      have hh : (⟨a, hD.1 a ha⟩ : {x : V // x ∈ B}) ≤ dd ⊓ ddᶜ := le_inf (hd.2 a ha) had
      have he : (⟨a, hD.1 a ha⟩ : {x : V // x ∈ B}) = ⊥ := le_bot_iff.mp (by simpa using hh)
      exact congrArg Subtype.val he
    exact hD.2.1 (haz ▸ ha)
  exact he ▸ h.order_refl hd.1

theorem downwardClosure_openDense (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H o) :
    IsOpenDenseBooleanSubset (booleanDownwardClosure H B m c z) B m c z := by
  refine ⟨⟨sep_subset, ?_, ?_⟩, ?_⟩
  · intro hz
    exact (mem_booleanDownwardClosure.mp hz).2.1 rfl
  · intro b hb hbz
    have hone : m ‘ ⟨o, b⟩ₖ ≠ z := by rw [h.meet_comm h.one_mem hb, h.meet_one hb]; exact hbz
    obtain ⟨a, ha, hne⟩ := h.join_meets_nonzero hH hs hb hone
    exact ⟨m ‘ ⟨a, b⟩ₖ, mem_booleanDownwardClosure.mpr
      ⟨h.meet_mem (hH a ha) hb, hne, a, ha, h.meet_le_left (hH a ha) hb⟩,
      h.meet_le_right (hH a ha) hb⟩
  · intro d hd b hb hbz hbd
    obtain ⟨hdB, _, a, ha, hda⟩ := mem_booleanDownwardClosure.mp hd
    exact mem_booleanDownwardClosure.mpr ⟨hb, hbz, a, ha,
      h.order_trans hb hdB (hH a ha) hbd hda⟩

end IsBooleanAlgebraOn

variable [V ⊧ₘ* 𝗭𝗙]

/-- Unique Boolean meets form an internal family by Replacement, without AC. -/
theorem IsCompleteBooleanAlgebraOn.exists_meet_family {B j m c z o I : V}
    (h : IsCompleteBooleanAlgebraOn B j m c z o) (S : V → V)
    (hDef : ℒₛₑₜ-function₁[V] S) (hS : ∀ i ∈ I, S i ⊆ B) :
    ∃ f ∈ B ^ I, ∀ i ∈ I, IsBooleanMeet B m c z (S i) (f ‘ i) := by
  letI := hDef
  have hRel : ℒₛₑₜ-relation[V] (fun i y ↦ IsBooleanMeet B m c z (S i) y) := by
    unfold IsBooleanMeet BooleanLowerBound booleanOrder booleanDifference
    definability
  obtain ⟨f, hf, hDom, hGraph⟩ := replacement_graph_exists_on_of_definableRelation
    I (fun i y ↦ IsBooleanMeet B m c z (S i) y) hRel (by
      intro i hi
      obtain ⟨y, hy⟩ := (h.2 (S i) (hS i hi)).2
      exact ⟨y, hy, fun w hw ↦ h.1.booleanMeet_unique hw hy⟩)
  have hfR : f ∈ (range f) ^ I := hDom ▸ isFunction_iff.mp hf
  have hval (i : V) (hi : i ∈ I) : IsBooleanMeet B m c z (S i) (f ‘ i) := by
    obtain ⟨y, hy⟩ := (exists_unique_of_mem_function hfR i hi).exists
    exact (value_eq_of_kpair_mem hfR hy).symm ▸ (hGraph i hi y).mp hy
  have hRange : range f ⊆ B := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := function_range_preimage hfR hy
    exact (hval i hi).1.1
  exact ⟨f, mem_function_of_mem_function_of_subset hfR hRange, hval⟩

end LO.FirstOrder.SetTheory
