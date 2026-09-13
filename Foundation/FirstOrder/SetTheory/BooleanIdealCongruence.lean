module

public import Foundation.FirstOrder.SetTheory.BooleanFilters
public import Foundation.FirstOrder.SetTheory.BooleanHomomorphism
public import Foundation.FirstOrder.SetTheory.Quotient
public import Mathlib.Order.SymmDiff

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def booleanKernel (f B Z : V) : V := {a ∈ B ; f ‘ a = Z}
@[simp] theorem mem_booleanKernel {f B Z a : V} : a ∈ booleanKernel f B Z ↔ a ∈ B ∧ f ‘ a = Z := mem_sep_iff
instance booleanKernel.definable : ℒₛₑₜ-function₃[V] booleanKernel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K f B Z : V ↦ ∀ a, a ∈ K ↔ a ∈ B ∧ f ‘ a = Z) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanKernel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_booleanKernel]

theorem IsBooleanHomomorphism.kernel_isIdeal {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanIdealOn (booleanKernel f B Z) B j m c z o := by
  refine ⟨sep_subset, mem_booleanKernel.mpr ⟨hB.zero_mem, hf.map_zero⟩, ?_, ?_, ?_⟩
  · intro ho
    exact hD.zero_ne_one ((mem_booleanKernel.mp ho).2.symm.trans hf.map_one)
  · intro a ha b hb
    obtain ⟨haB, ha⟩ := mem_booleanKernel.mp ha
    obtain ⟨hbB, hb⟩ := mem_booleanKernel.mp hb
    refine mem_booleanKernel.mpr ⟨hB.join_mem haB hbB, ?_⟩
    rw [hf.map_join haB hbB, ha, hb, hD.join_self hD.zero_mem]
  · intro a ha b hb hba
    obtain ⟨haB, ha⟩ := mem_booleanKernel.mp ha
    refine mem_booleanKernel.mpr ⟨hb, ?_⟩
    have he := hf.preserves_order hB hD hb haB hba
    rw [ha] at he
    exact hD.order_antisymm (hf.value_mem hb) hD.zero_mem he (hD.zero_le (hf.value_mem hb))

noncomputable def booleanSymmDiff (j m c a b : V) : V :=
  j ‘ ⟨booleanDifference m c a b, booleanDifference m c b a⟩ₖ

instance booleanSymmDiff.definable : Language.DefinableFunction₅ ℒₛₑₜ (booleanSymmDiff (V := V)) := by
  unfold booleanSymmDiff booleanDifference
  definability

noncomputable def booleanIdealRelation (I B j m c : V) : V :=
  sep (B ×ˢ B) (fun p ↦ booleanSymmDiff j m c (kpair.π₁ p) (kpair.π₂ p) ∈ I)
    (by unfold booleanSymmDiff booleanDifference; definability)

@[simp] theorem mem_booleanIdealRelation {I B j m c a b : V} :
    ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c ↔ a ∈ B ∧ b ∈ B ∧ booleanSymmDiff j m c a b ∈ I := by
  simp [booleanIdealRelation, and_assoc]

/-- A proof-only interface to lattice identities on the carrier. Every
operation and comparison is the given internal set operation/relation.
No representatives or witnesses are selected by this construction. -/
noncomputable def IsBooleanAlgebraOn.carrierAlgebra {B j m c z o : V}
    (h : IsBooleanAlgebraOn B j m c z o) : BooleanAlgebra {a : V // a ∈ B} where
  le a b := ⟨a.val, b.val⟩ₖ ∈ booleanOrder B m c z
  le_refl a := h.order_refl a.property
  le_trans a b d := h.order_trans a.property b.property d.property
  le_antisymm a b hab hba := Subtype.ext (h.order_antisymm a.property b.property hab hba)
  sup a b := ⟨j ‘ ⟨a.val, b.val⟩ₖ, h.join_mem a.property b.property⟩
  inf a b := ⟨m ‘ ⟨a.val, b.val⟩ₖ, h.meet_mem a.property b.property⟩
  le_sup_left a b := h.le_join_left a.property b.property
  le_sup_right a b := h.le_join_right a.property b.property
  sup_le a b d := h.join_le a.property b.property d.property
  inf_le_left a b := h.meet_le_left a.property b.property
  inf_le_right a b := h.meet_le_right a.property b.property
  le_inf a b d := h.le_meet b.property d.property a.property
  le_sup_inf a b d := by
    change ⟨m ‘ ⟨j ‘ ⟨a.val, b.val⟩ₖ, j ‘ ⟨a.val, d.val⟩ₖ⟩ₖ,
      j ‘ ⟨a.val, m ‘ ⟨b.val, d.val⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rw [← h.join_distrib a.property b.property d.property]
    exact h.order_refl (h.join_mem a.property (h.meet_mem b.property d.property))
  compl a := ⟨c ‘ a.val, h.compl_mem a.property⟩
  top := ⟨o, h.one_mem⟩
  bot := ⟨z, h.zero_mem⟩
  le_top a := h.le_one a.property
  bot_le a := h.zero_le a.property
  inf_compl_le_bot a := by
    change ⟨m ‘ ⟨a.val, c ‘ a.val⟩ₖ, z⟩ₖ ∈ booleanOrder B m c z
    rw [h.meet_compl a.property]
    exact h.order_refl h.zero_mem
  top_le_sup_compl a := by
    change ⟨o, j ‘ ⟨a.val, c ‘ a.val⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rw [h.join_compl a.property]
    exact h.order_refl h.one_mem

namespace IsBooleanAlgebraOn
variable {I B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
variable (hI : IsBooleanIdealOn I B j m c z o)
include h hI

theorem idealRelation_isEquivalence : IsEquivalenceOn (booleanIdealRelation I B j m c) B := by
  letI := h.carrierAlgebra
  have hDown : ∀ a b : {a : V // a ∈ B}, b.val ∈ I → a ≤ b → a.val ∈ I :=
    fun a b hb hab ↦ hI.2.2.2.2 b.val hb a.val a.property hab
  have hSup : ∀ a b : {a : V // a ∈ B}, a.val ∈ I → b.val ∈ I → (a ⊔ b).val ∈ I :=
    fun a b ha hb ↦ hI.2.2.2.1 a.val ha b.val hb
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro a ha
    refine mem_booleanIdealRelation.mpr ⟨ha, ha, ?_⟩
    have he := congrArg Subtype.val (symmDiff_self (⟨a, ha⟩ : {a : V // a ∈ B}))
    change booleanSymmDiff j m c a a = z at he
    exact he.symm ▸ hI.2.1
  · intro a ha b hb hab
    refine mem_booleanIdealRelation.mpr ⟨hb, ha, ?_⟩
    have he := congrArg Subtype.val (symmDiff_comm (⟨b, hb⟩ : {a : V // a ∈ B}) ⟨a, ha⟩)
    change booleanSymmDiff j m c b a = booleanSymmDiff j m c a b at he
    exact he.symm ▸ (mem_booleanIdealRelation.mp hab).2.2
  · intro a ha b hb d hd hab hbd
    refine mem_booleanIdealRelation.mpr ⟨ha, hd, ?_⟩
    exact hDown _ _ (hSup _ _ (mem_booleanIdealRelation.mp hab).2.2 (mem_booleanIdealRelation.mp hbd).2.2)
      (symmDiff_triangle (⟨a, ha⟩ : {a : V // a ∈ B}) ⟨b, hb⟩ ⟨d, hd⟩)

theorem idealRelation_compl {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c) :
    ⟨c ‘ a, c ‘ b⟩ₖ ∈ booleanIdealRelation I B j m c := by
  letI := h.carrierAlgebra
  refine mem_booleanIdealRelation.mpr ⟨h.compl_mem ha, h.compl_mem hb, ?_⟩
  have he := congrArg Subtype.val (compl_symmDiff_compl (a := (⟨a, ha⟩ : {a : V // a ∈ B})) (b := ⟨b, hb⟩))
  change booleanSymmDiff j m c (c ‘ a) (c ‘ b) = booleanSymmDiff j m c a b at he
  exact he.symm ▸ (mem_booleanIdealRelation.mp hab).2.2

theorem idealRelation_meet {a b d e : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c)
    (hde : ⟨d, e⟩ₖ ∈ booleanIdealRelation I B j m c) :
    ⟨m ‘ ⟨a, d⟩ₖ, m ‘ ⟨b, e⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c := by
  letI := h.carrierAlgebra
  have hDown : ∀ x y : {a : V // a ∈ B}, y.val ∈ I → x ≤ y → x.val ∈ I :=
    fun x y hy hxy ↦ hI.2.2.2.2 y.val hy x.val x.property hxy
  have hLeft : ⟨m ‘ ⟨a, d⟩ₖ, m ‘ ⟨b, d⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c := by
    refine mem_booleanIdealRelation.mpr ⟨h.meet_mem ha hd, h.meet_mem hb hd, ?_⟩
    have hle : symmDiff ((⟨a, ha⟩ : {a : V // a ∈ B}) ⊓ ⟨d, hd⟩) (⟨b, hb⟩ ⊓ ⟨d, hd⟩) ≤
        symmDiff ⟨a, ha⟩ ⟨b, hb⟩ := by
      rw [← inf_symmDiff_distrib_right]
      exact inf_le_left
    exact hDown _ _ (mem_booleanIdealRelation.mp hab).2.2 hle
  have hRight : ⟨m ‘ ⟨b, d⟩ₖ, m ‘ ⟨b, e⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c := by
    refine mem_booleanIdealRelation.mpr ⟨h.meet_mem hb hd, h.meet_mem hb he, ?_⟩
    have hle : symmDiff ((⟨b, hb⟩ : {a : V // a ∈ B}) ⊓ ⟨d, hd⟩) (⟨b, hb⟩ ⊓ ⟨e, he⟩) ≤
        symmDiff ⟨d, hd⟩ ⟨e, he⟩ := by
      rw [← inf_symmDiff_distrib_left]
      exact inf_le_right
    exact hDown _ _ (mem_booleanIdealRelation.mp hde).2.2 hle
  exact (h.idealRelation_isEquivalence hI).transitive _ (h.meet_mem ha hd) _ (h.meet_mem hb hd)
    _ (h.meet_mem hb he) hLeft hRight

theorem idealRelation_join {a b d e : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c)
    (hde : ⟨d, e⟩ₖ ∈ booleanIdealRelation I B j m c) :
    ⟨j ‘ ⟨a, d⟩ₖ, j ‘ ⟨b, e⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c := by
  have hMeet := h.idealRelation_meet hI (h.compl_mem ha) (h.compl_mem hb) (h.compl_mem hd) (h.compl_mem he)
    (h.idealRelation_compl hI ha hb hab) (h.idealRelation_compl hI hd he hde)
  have hComp := h.idealRelation_compl hI (h.meet_mem (h.compl_mem ha) (h.compl_mem hd))
    (h.meet_mem (h.compl_mem hb) (h.compl_mem he)) hMeet
  rwa [← h.deMorgan_join ha hd, ← h.deMorgan_join hb he,
    h.compl_involutive (h.join_mem ha hd), h.compl_involutive (h.join_mem hb he)] at hComp

theorem idealRelation_zero_iff {a : V} (ha : a ∈ B) :
    ⟨a, z⟩ₖ ∈ booleanIdealRelation I B j m c ↔ a ∈ I := by
  letI := h.carrierAlgebra
  have he := congrArg Subtype.val (symmDiff_bot (a := (⟨a, ha⟩ : {a : V // a ∈ B})))
  change booleanSymmDiff j m c a z = a at he
  simp only [mem_booleanIdealRelation, ha, h.zero_mem, he, true_and]

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
