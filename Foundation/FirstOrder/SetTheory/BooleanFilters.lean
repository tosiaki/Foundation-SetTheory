module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebraOrder
public import Foundation.FirstOrder.SetTheory.GeneratedFilter
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Proper filters on the indicated Boolean algebra data. -/
def IsBooleanFilterOn (F B j m c z o : V) : Prop :=
  F ⊆ B ∧ o ∈ F ∧ z ∉ F ∧
  (∀ a ∈ F, ∀ b ∈ F, m ‘ ⟨a, b⟩ₖ ∈ F) ∧
  (∀ a ∈ F, ∀ b ∈ B, ⟨a, b⟩ₖ ∈ booleanOrder B m c z → b ∈ F)

/-- Proper ideals on the indicated Boolean algebra data. -/
def IsBooleanIdealOn (I B j m c z o : V) : Prop :=
  I ⊆ B ∧ z ∈ I ∧ o ∉ I ∧
  (∀ a ∈ I, ∀ b ∈ I, j ‘ ⟨a, b⟩ₖ ∈ I) ∧
  (∀ a ∈ I, ∀ b ∈ B, ⟨b, a⟩ₖ ∈ booleanOrder B m c z → b ∈ I)

instance IsBooleanFilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsBooleanFilterOn
  apply Language.Definable.and
  · definability
  · apply Language.Definable.and
    · definability
    · apply Language.Definable.and
      · definability
      · apply Language.Definable.and
        · definability
        · apply Language.Definable.all
          apply Language.Definable.imp
          · definability
          · apply Language.Definable.all
            apply Language.Definable.imp
            · definability
            · apply Language.Definable.imp
              · apply Language.DefinableRel.comp (P := Membership.mem)
                · exact Language.DefinableFunction₄.comp (F := booleanOrder)
                    (by definability) (by definability) (by definability) (by definability)
                · definability
              · definability
instance IsBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsBooleanIdealOn
  apply Language.Definable.and
  · definability
  · apply Language.Definable.and
    · definability
    · apply Language.Definable.and
      · definability
      · apply Language.Definable.and
        · definability
        · apply Language.Definable.all
          apply Language.Definable.imp
          · definability
          · apply Language.Definable.all
            apply Language.Definable.imp
            · definability
            · apply Language.Definable.imp
              · apply Language.DefinableRel.comp (P := Membership.mem)
                · exact Language.DefinableFunction₄.comp (F := booleanOrder)
                    (by definability) (by definability) (by definability) (by definability)
                · definability
              · definability

noncomputable def principalBooleanFilter (B m c z a : V) : V :=
  sep B (fun b ↦ ⟨a, b⟩ₖ ∈ booleanOrder B m c z)
    (by unfold booleanOrder booleanDifference; definability)
noncomputable def principalBooleanIdeal (B m c z a : V) : V :=
  sep B (fun b ↦ ⟨b, a⟩ₖ ∈ booleanOrder B m c z)
    (by unfold booleanOrder booleanDifference; definability)

@[simp] theorem mem_principalBooleanFilter {B m c z a b : V} :
    b ∈ principalBooleanFilter B m c z a ↔ b ∈ B ∧ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff
@[simp] theorem mem_principalBooleanIdeal {B m c z a b : V} :
    b ∈ principalBooleanIdeal B m c z a ↔ b ∈ B ∧ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff

def IsPrincipalBooleanFilterOn (F B j m c z o : V) : Prop :=
  ∃ a ∈ B, a ≠ z ∧ F = principalBooleanFilter B m c z a
def IsPrincipalBooleanIdealOn (I B j m c z o : V) : Prop :=
  ∃ a ∈ B, a ≠ o ∧ I = principalBooleanIdeal B m c z a

instance principalBooleanFilter.definable : Language.DefinableFunction₅ ℒₛₑₜ
    (principalBooleanFilter (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun F B m c z a : V ↦
      ∀ b, b ∈ F ↔ b ∈ B ∧ ⟨a, b⟩ₖ ∈ booleanOrder B m c z) := by
    unfold booleanOrder booleanDifference
    definability
  apply hd.of_iff
  intro v
  change v 0 = principalBooleanFilter (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_principalBooleanFilter]

instance principalBooleanIdeal.definable : Language.DefinableFunction₅ ℒₛₑₜ
    (principalBooleanIdeal (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun I B m c z a : V ↦
      ∀ b, b ∈ I ↔ b ∈ B ∧ ⟨b, a⟩ₖ ∈ booleanOrder B m c z) := by
    unfold booleanOrder booleanDifference
    definability
  apply hd.of_iff
  intro v
  change v 0 = principalBooleanIdeal (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_principalBooleanIdeal]

instance IsPrincipalBooleanFilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsPrincipalBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsPrincipalBooleanFilterOn
  apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  · apply Language.Definable.and
    · definability
    · apply Language.DefinableRel.comp (P := Eq)
      · exact Language.DefinableFunction.projection 1
      · exact Language.DefinableFunction₅.comp (F := principalBooleanFilter)
          (by definability) (by definability) (by definability) (by definability) (by definability)
instance IsPrincipalBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsPrincipalBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsPrincipalBooleanIdealOn
  apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  · apply Language.Definable.and
    · definability
    · apply Language.DefinableRel.comp (P := Eq)
      · exact Language.DefinableFunction.projection 1
      · exact Language.DefinableFunction₅.comp (F := principalBooleanIdeal)
          (by definability) (by definability) (by definability) (by definability) (by definability)

namespace IsBooleanFilterOn
variable {F B j m c z o : V} (hF : IsBooleanFilterOn F B j m c z o)
include hF
theorem subset_carrier : F ⊆ B := hF.1
theorem one_mem : o ∈ F := hF.2.1
theorem zero_not_mem : z ∉ F := hF.2.2.1
theorem meet_mem {a b : V} (ha : a ∈ F) (hb : b ∈ F) : m ‘ ⟨a, b⟩ₖ ∈ F := hF.2.2.2.1 a ha b hb
theorem upward {a b : V} (ha : a ∈ F) (hb : b ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanOrder B m c z) : b ∈ F := hF.2.2.2.2 a ha b hb hab
end IsBooleanFilterOn

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem principalBooleanFilter_isFilter {a : V} (ha : a ∈ B) (haz : a ≠ z) :
    IsBooleanFilterOn (principalBooleanFilter B m c z a) B j m c z o := by
  refine ⟨sep_subset, mem_principalBooleanFilter.mpr ⟨h.one_mem, h.le_one ha⟩, ?_, ?_, ?_⟩
  · intro hz
    exact haz (h.order_antisymm ha h.zero_mem (mem_principalBooleanFilter.mp hz).2 (h.zero_le ha))
  · intro x hx y hy
    obtain ⟨hxB, hax⟩ := mem_principalBooleanFilter.mp hx
    obtain ⟨hyB, hay⟩ := mem_principalBooleanFilter.mp hy
    exact mem_principalBooleanFilter.mpr ⟨h.meet_mem hxB hyB, h.le_meet hxB hyB ha hax hay⟩
  · intro x hx y hy hxy
    obtain ⟨hxB, hax⟩ := mem_principalBooleanFilter.mp hx
    exact mem_principalBooleanFilter.mpr ⟨hy, h.order_trans ha hxB hy hax hxy⟩

theorem principalBooleanIdeal_isIdeal {a : V} (ha : a ∈ B) (hao : a ≠ o) :
    IsBooleanIdealOn (principalBooleanIdeal B m c z a) B j m c z o := by
  refine ⟨sep_subset, mem_principalBooleanIdeal.mpr ⟨h.zero_mem, h.zero_le ha⟩, ?_, ?_, ?_⟩
  · intro ho
    exact hao (h.order_antisymm ha h.one_mem (h.le_one ha) (mem_principalBooleanIdeal.mp ho).2)
  · intro x hx y hy
    obtain ⟨hxB, hxa⟩ := mem_principalBooleanIdeal.mp hx
    obtain ⟨hyB, hya⟩ := mem_principalBooleanIdeal.mp hy
    exact mem_principalBooleanIdeal.mpr ⟨h.join_mem hxB hyB, h.join_le hxB hyB ha hxa hya⟩
  · intro x hx y hy hyx
    obtain ⟨hxB, hxa⟩ := mem_principalBooleanIdeal.mp hx
    exact mem_principalBooleanIdeal.mpr ⟨hy, h.order_trans hy hxB ha hyx hxa⟩
end IsBooleanAlgebraOn

theorem IsBooleanFilterOn.sInter {K B j m c z o : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsBooleanFilterOn F B j m c z o) :
    IsBooleanFilterOn (⋂ˢ K) B j m c z o := by
  letI := hK
  obtain ⟨F, hF⟩ := hK
  refine ⟨fun a ha ↦ (h F hF).1 a (mem_sInter_iff_of_nonempty.mp ha F hF), ?_, ?_, ?_, ?_⟩
  · exact mem_sInter_iff_of_nonempty.mpr (fun A hA ↦ (h A hA).one_mem)
  · exact fun hz ↦ (h F hF).zero_not_mem (mem_sInter_iff_of_nonempty.mp hz F hF)
  · intro a ha b hb
    exact mem_sInter_iff_of_nonempty.mpr (fun A hA ↦ (h A hA).meet_mem
      (mem_sInter_iff_of_nonempty.mp ha A hA) (mem_sInter_iff_of_nonempty.mp hb A hA))
  · intro a ha b hb hab
    exact mem_sInter_iff_of_nonempty.mpr (fun A hA ↦ (h A hA).upward
      (mem_sInter_iff_of_nonempty.mp ha A hA) hb hab)

theorem IsBooleanFilterOn.sUnion_of_directed {K B j m c z o : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsBooleanFilterOn F B j m c z o)
    (hDir : ∀ F ∈ K, ∀ G ∈ K, ∃ H ∈ K, F ⊆ H ∧ G ⊆ H) :
    IsBooleanFilterOn (⋃ˢ K) B j m c z o := by
  obtain ⟨F, hF⟩ := hK
  refine ⟨?_, mem_sUnion_iff.mpr ⟨F, hF, (h F hF).one_mem⟩, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
    exact (h A hA).1 a haA
  · intro hz
    obtain ⟨A, hA, hzA⟩ := mem_sUnion_iff.mp hz
    exact (h A hA).zero_not_mem hzA
  · intro a ha b hb
    obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
    obtain ⟨C, hC, hbC⟩ := mem_sUnion_iff.mp hb
    obtain ⟨H, hH, hAH, hCH⟩ := hDir A hA C hC
    exact mem_sUnion_iff.mpr ⟨H, hH, (h H hH).meet_mem (hAH a haA) (hCH b hbC)⟩
  · intro a ha b hb hab
    obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
    exact mem_sUnion_iff.mpr ⟨A, hA, (h A hA).upward haA hb hab⟩

theorem IsBooleanFilterOn.sUnion_of_chain {K B j m c z o : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsBooleanFilterOn F B j m c z o)
    (hChain : ∀ F ∈ K, ∀ G ∈ K, F ⊆ G ∨ G ⊆ F) :
    IsBooleanFilterOn (⋃ˢ K) B j m c z o := by
  apply IsBooleanFilterOn.sUnion_of_directed hK h
  intro F hF G hG
  rcases hChain F hF G hG with hFG | hGF
  · exact ⟨G, hG, hFG, subset_refl G⟩
  · exact ⟨F, hF, subset_refl F, hGF⟩

end LO.FirstOrder.SetTheory
