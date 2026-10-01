module

public import Foundation.FirstOrder.SetTheory.MeasurableCardinal
public import Foundation.FirstOrder.SetTheory.StrongLimit

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The side of a two-piece split selected by an ultrafilter. -/
noncomputable def ultrafilterSide (U X A : V) : V := by
  classical
  exact if A ∈ U then A else X \ A

instance ultrafilterSide.definable : ℒₛₑₜ-function₃[V] ultrafilterSide := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B U X A ↦
      (A ∈ U ∧ B = A) ∨ (A ∉ U ∧ B = X \ A)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ultrafilterSide (v 1) (v 2) (v 3) ↔ _
  unfold ultrafilterSide
  split_ifs <;> simp_all

/-- Decide each coordinate of an injectively indexed binary family. The
intersection of the chosen sides can contain at most one index. -/
theorem IsMeasurableCardinal.not_cardLE_binary_power {κ μ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) (hsmall : μ <# κ) :
    ¬ κ ≤# (2 : V) ^ μ := by
  classical
  intro hle
  obtain ⟨e, he, hinj⟩ := hle
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  let Z : V → V := fun i ↦ {x ∈ κ; (e ‘ x) ‘ i = (0 : V)}
  have hZdef : ℒₛₑₜ-function₁[V] Z := by
    have hd : ℒₛₑₜ-relation[V] (fun A i ↦ ∀ x, x ∈ A ↔ x ∈ κ ∧ (e ‘ x) ‘ i = (0 : V)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = Z (v 1) ↔ _
    simp only [mem_ext_iff, Z, mem_sep_iff]
  letI := hZdef
  let F : V → V := fun i ↦ ultrafilterSide U κ (Z i)
  have hFdef : ℒₛₑₜ-function₁[V] F := by
    exact Language.DefinableFunction₃.comp (F := ultrafilterSide)
      (by definability) (by definability) hZdef
  have hFU : ∀ i ∈ μ, F i ∈ U := by
    intro i _
    dsimp [F, ultrafilterSide]
    split_ifs with hh
    · exact hh
    · exact (hU.complement_mem_iff (fun x hx ↦ (mem_sep_iff.mp hx).1)).mpr hh
  obtain ⟨f, hf, hgraph⟩ := graph_exists_mem_function_of_definableFunction μ U F hFdef hFU
  have hv (i : V) (hi : i ∈ μ) : f ‘ i = F i :=
    value_eq_of_kpair_mem hf ((hgraph i hi _).mpr rfl)
  let I := intersectionWithin κ (range f)
  have hIU : I ∈ U := hc.2 (range f) (range_subset_of_mem_function hf)
    ⟨(hAC.range_cardLE hf).trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans (hAC.range_cardLE hf))⟩
  obtain ⟨x, hxI⟩ := hU.1.member_nonempty hIU
  have hxκ := (mem_intersectionWithin.mp hxI).1
  have hefun (z : V) (hz : z ∈ κ) : e ‘ z ∈ (2 : V) ^ μ :=
    range_subset_of_mem_function he _ (value_mem_range he hz)
  have hIsing : I ⊆ ({x} : V) := by
    intro y hyI
    have hyκ := (mem_intersectionWithin.mp hyI).1
    have hcoord : ∀ i ∈ μ, (e ‘ y) ‘ i = (e ‘ x) ‘ i := by
      intro i hi
      have hxf := (mem_intersectionWithin.mp hxI).2 _ (value_mem_range hf hi)
      have hyf := (mem_intersectionWithin.mp hyI).2 _ (value_mem_range hf hi)
      rw [hv i hi] at hxf hyf
      by_cases hZi : Z i ∈ U
      · have hxZ : x ∈ Z i := by simpa only [F, ultrafilterSide, if_pos hZi] using hxf
        have hyZ : y ∈ Z i := by simpa only [F, ultrafilterSide, if_pos hZi] using hyf
        exact (mem_sep_iff.mp hyZ).2.trans (mem_sep_iff.mp hxZ).2.symm
      · have hxZ : x ∉ Z i := (mem_sdiff_iff.mp (show x ∈ κ \ Z i by
          simpa only [F, ultrafilterSide, if_neg hZi] using hxf)).2
        have hyZ : y ∉ Z i := (mem_sdiff_iff.mp (show y ∈ κ \ Z i by
          simpa only [F, ultrafilterSide, if_neg hZi] using hyf)).2
        have hx0 : (e ‘ x) ‘ i ≠ (0 : V) := fun hh ↦ hxZ (mem_sep_iff.mpr ⟨hxκ, hh⟩)
        have hy0 : (e ‘ y) ‘ i ≠ (0 : V) := fun hh ↦ hyZ (mem_sep_iff.mpr ⟨hyκ, hh⟩)
        have hxbit := (mem_two_iff _).mp (range_subset_of_mem_function (hefun x hxκ) _
          (value_mem_range (hefun x hxκ) hi))
        have hybit := (mem_two_iff _).mp (range_subset_of_mem_function (hefun y hyκ) _
          (value_mem_range (hefun y hyκ) hi))
        exact (hybit.resolve_left hy0).trans (hxbit.resolve_left hx0).symm
    have hvalues : e ‘ y = e ‘ x := by
      apply function_ext (hefun y hyκ) (hefun x hxκ)
      intro i hi b _ hib
      have hvy := value_eq_of_kpair_mem (hefun y hyκ) hib
      obtain ⟨d, _, hid⟩ := exists_of_mem_function (hefun x hxκ) i hi
      have hdb := (value_eq_of_kpair_mem (hefun x hxκ) hid).symm.trans
        ((hcoord i hi).symm.trans hvy)
      exact hdb ▸ hid
    obtain ⟨b, _, hyb⟩ := exists_of_mem_function he y hyκ
    obtain ⟨d, _, hxd⟩ := exists_of_mem_function he x hxκ
    have hbd := (value_eq_of_kpair_mem he hyb).symm.trans
      (hvalues.trans (value_eq_of_kpair_mem he hxd))
    exact mem_singleton_iff.mpr (hinj y x d (hbd ▸ hyb) hxd)
  have hsingU := hU.1.upward I hIU {x} hIsing
    (fun y hy ↦ (mem_singleton_iff.mp hy) ▸ hxκ)
  exact hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hxκ, hsingU⟩)

theorem IsMeasurableCardinal.isStrongLimitCardinal {κ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) : IsStrongLimitCardinal κ := by
  refine ⟨h.1, h.1.1.transitive _ h.2.1, ?_⟩
  intro μ hμκ hμ
  have hno := h.not_cardLE_binary_power hAC ((cardLT_iff_mem_of_isCardinal hμ h.1).mpr hμκ)
  refine ⟨?_, hno⟩
  have hp := hAC.card_spec ((2 : V) ^ μ)
  letI := hp.1.1
  letI := h.1.1
  rcases IsOrdinal.subset_or_supset (α := card ((2 : V) ^ μ)) (β := κ) with hs | hs
  · exact hp.2.ge.trans (cardLE_of_subset hs)
  · exact (hno ((cardLE_of_subset hs).trans hp.2.le)).elim

end LO.FirstOrder.SetTheory
