module

public import Foundation.FirstOrder.SetTheory.BooleanIntervalCompleteness
public import Foundation.FirstOrder.SetTheory.BooleanAtoms
public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Saturation of the actual set-coded relative Boolean algebra below p. -/
noncomputable def booleanIntervalSaturation (B m c z p : V) : V :=
  booleanSaturation (booleanInterval B m p)
    (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
    (booleanIntervalComplement B m c p) z p

instance booleanIntervalSaturation.definable : Language.DefinableFunction₅ ℒₛₑₜ
    (booleanIntervalSaturation (V := V)) := by
  unfold booleanIntervalSaturation
  exact Language.DefinableFunction₅.comp (F := booleanSaturation)
    (by definability) (by definability)
    (Language.DefinableFunction₄.comp (F := booleanIntervalComplement)
      (by definability) (by definability) (by definability) (by definability))
    (by definability) (by definability)

instance booleanIntervalSaturation.definable_right (B m c z : V) :
    ℒₛₑₜ-function₁[V] (booleanIntervalSaturation B m c z) := by
  exact Language.DefinableFunction₅.comp (F := booleanIntervalSaturation)
    (by definability) (by definability) (by definability) (by definability) (by definability)

theorem booleanIntervalSaturation_isCardinal (B m c z p : V) :
    IsCardinal (booleanIntervalSaturation B m c z p) := booleanSaturation_isCardinal ..

theorem omega_subset_booleanIntervalSaturation (B m c z p : V) :
    (ω : V) ⊆ booleanIntervalSaturation B m c z p :=
  omega_subset_booleanSaturation _ _ _ _ _

/-- Stability is only imposed at nonzero elements. -/
def IsSaturationStableBooleanElement (B m c z p : V) : Prop :=
  p ∈ B ∧ p ≠ z ∧ ∀ q ∈ booleanInterval B m p, q ≠ z →
    booleanIntervalSaturation B m c z q = booleanIntervalSaturation B m c z p

instance IsSaturationStableBooleanElement.definable :
    ℒₛₑₜ-relation₅[V] IsSaturationStableBooleanElement := by
  unfold IsSaturationStableBooleanElement
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  apply Language.Definable.imp
  · definability
  apply Language.DefinableRel.comp (P := Eq)
  · exact Language.DefinableFunction₅.comp (F := booleanIntervalSaturation)
      (by definability) (by definability) (by definability) (by definability) (by definability)
  · exact Language.DefinableFunction₅.comp (F := booleanIntervalSaturation)
      (by definability) (by definability) (by definability) (by definability) (by definability)

theorem IsBooleanAtom.isSaturationStable {B m c z p : V} (hp : IsBooleanAtom B m z p) :
    IsSaturationStableBooleanElement B m c z p := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro q hq hqz
  rcases hp.2.2 q hq with he | he
  · exact (hqz he).elim
  · rw [he]

/-- A useful comparison principle independent of the particular way the
smaller algebra is represented: it suffices to preserve antichains. -/
theorem booleanSaturation_subset_of_antichain_transfer
    {A j m c z o D J M C Z O : V}
    (hA : IsCompleteBooleanAlgebraOn A j m c z o)
    (hD : IsCompleteBooleanAlgebraOn D J M C Z O)
    (hTransfer : ∀ H : V, IsBooleanAntichainOn H A m z → IsBooleanAntichainOn H D M Z) :
    booleanSaturation A m c z o ⊆ booleanSaturation D M C Z O := by
  apply (booleanSaturation_spec A m c z o).2
  apply (hA.saturated_iff_no_antichain (booleanSaturation_isCardinal D M C Z O)
    (omega_subset_booleanSaturation D M C Z O)).mpr
  rintro ⟨H, hH, he⟩
  exact (hD.saturated_iff_no_antichain (booleanSaturation_isCardinal D M C Z O)
    (omega_subset_booleanSaturation D M C Z O)).mp
    (booleanSaturation_spec D M C Z O).1 ⟨H, hTransfer H hH, he⟩

namespace IsCompleteBooleanAlgebraOn
variable {B j m c z o p q : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

/-- Even in ZF, the saturation cardinal cannot inject into any antichain.
Restricting to the injection's range produces a forbidden antichain. -/
theorem saturation_not_cardLE_antichain {H : V} (hH : IsBooleanAntichainOn H B m z) :
    ¬ booleanSaturation B m c z o ≤# H := by
  rintro ⟨f, hf, hi⟩
  have hSub := range_subset_of_mem_function hf
  have hAnti : IsBooleanAntichainOn (range f) B m z :=
    ⟨subset_trans hSub hH.1, fun hz ↦ hH.2.1 (hSub z hz),
      fun a ha b hb hab ↦ hH.2.2 a (hSub a ha) b (hSub b hb) hab⟩
  exact (h.saturated_iff_no_antichain (booleanSaturation_isCardinal B m c z o)
    (omega_subset_booleanSaturation B m c z o)).mp (booleanSaturation_spec B m c z o).1
    ⟨range f, hAnti, (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hi, rfl⟩).symm⟩

/-- AC makes every antichain well-orderable, turning the preceding
non-injection statement into the strict cardinal bound. -/
theorem antichain_cardLT_saturation (hAC : HasChoice V) {H : V}
    (hH : IsBooleanAntichainOn H B m z) : H <# booleanSaturation B m c z o := by
  have hNo := h.saturation_not_cardLE_antichain hH
  have hCard := hAC.card_spec H
  letI : IsOrdinal (card H) := hCard.1.1
  letI : IsOrdinal (booleanSaturation B m c z o) := (booleanSaturation_isCardinal B m c z o).1
  refine ⟨?_, hNo⟩
  rcases IsOrdinal.subset_or_supset (α := card H) (β := booleanSaturation B m c z o) with hSub | hSub
  · exact hCard.2.ge.trans (cardLE_of_subset hSub)
  · exact (hNo ((cardLE_of_subset hSub).trans hCard.2.le)).elim

theorem intervalSaturation_subset (hp : p ∈ B) (hpz : p ≠ z) :
    booleanIntervalSaturation B m c z p ⊆ booleanSaturation B m c z o := by
  apply booleanSaturation_subset_of_antichain_transfer (h.interval_isComplete hp hpz) h
  intro H hH
  exact (h.1.interval_antichain_iff hp hH.1).mp hH

theorem intervalSaturation_mono (hp : p ∈ B) (hpz : p ≠ z)
    (hq : q ∈ B) (hqz : q ≠ z) (hpq : ⟨p, q⟩ₖ ∈ booleanOrder B m c z) :
    booleanIntervalSaturation B m c z p ⊆ booleanIntervalSaturation B m c z q := by
  apply booleanSaturation_subset_of_antichain_transfer
    (h.interval_isComplete hp hpz) (h.interval_isComplete hq hqz)
  intro H hH
  apply (h.1.interval_antichain_iff hq
    (subset_trans hH.1 (h.1.interval_subset_of_le hp hq hpq))).mpr
  exact (h.1.interval_antichain_iff hp hH.1).mp hH

theorem intervalSaturation_one :
    booleanIntervalSaturation B m c z o = booleanSaturation B m c z o := by
  apply subset_antisymm (h.intervalSaturation_subset h.1.one_mem h.1.zero_ne_one.symm)
  apply booleanSaturation_subset_of_antichain_transfer h
    (h.interval_isComplete h.1.one_mem h.1.zero_ne_one.symm)
  intro H hH
  apply (h.1.interval_antichain_iff h.1.one_mem (by simpa only [h.1.interval_one] using hH.1)).mpr
  exact hH

/-- Stable elements are dense already in ZF. Minimize the definable
ordinal-valued saturation among the nonzero elements below p. -/
theorem exists_stable_below (hp : p ∈ B) (hpz : p ≠ z) :
    ∃ a ∈ booleanInterval B m p, IsSaturationStableBooleanElement B m c z a := by
  let P : V → Prop := fun κ ↦ ∃ a ∈ booleanInterval B m p,
    a ≠ z ∧ κ = booleanIntervalSaturation B m c z a
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  obtain ⟨κ, _, hκ, hLeast⟩ := exists_least_ordinal_of_exists P hP
    ⟨booleanIntervalSaturation B m c z p,
      (booleanIntervalSaturation_isCardinal B m c z p).1,
      p, h.1.interval_top_mem hp, hpz, rfl⟩
  obtain ⟨a, ha, haz, he⟩ := hκ
  have haB := (mem_booleanInterval.mp ha).1
  have hap := ((h.1.mem_interval_iff_le hp).mp ha).2
  refine ⟨a, ha, haB, haz, ?_⟩
  intro q hq hqz
  have hqB := (mem_booleanInterval.mp hq).1
  have hqa := ((h.1.mem_interval_iff_le haB).mp hq).2
  apply subset_antisymm (h.intervalSaturation_mono hqB hqz haB haz hqa)
  have hqp := h.1.interval_subset_of_le haB hp hap q hq
  simpa only [he] using hLeast (booleanIntervalSaturation B m c z q)
    (booleanIntervalSaturation_isCardinal B m c z q).1 ⟨q, hqp, hqz, rfl⟩

end IsCompleteBooleanAlgebraOn
end LO.FirstOrder.SetTheory
