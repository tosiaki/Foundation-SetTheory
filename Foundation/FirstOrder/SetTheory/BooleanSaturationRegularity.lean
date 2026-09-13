module

public import Foundation.FirstOrder.SetTheory.BooleanStableRegularity
public import Foundation.FirstOrder.SetTheory.BooleanPartitionBound
public import Foundation.FirstOrder.SetTheory.BooleanInfiniteAntichain

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem ordinal_subset_mem_trans {a b d : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hd : IsOrdinal d) (hab : a ⊆ b) (hbd : b ∈ d) : a ∈ d := by
  letI := ha
  letI := hb
  rcases IsOrdinal.subset_iff.mp hab with he | hm
  · rw [he]
    exact hbd
  · exact hd.transitive _ hbd _ hm

/-- The least strictly larger member of a cofinal set gives an injective
shift of that set. This avoids any recursive choice of distinct parents. -/
private theorem cofinal_successor_shift {S κ : V} (hκ : IsOrdinal κ) (hS : IsCofinal S κ) :
    ∃ n : V, n ∈ S ^ S ∧ Injective n ∧ ∀ s ∈ S, s ∈ n ‘ s := by
  let R : V → V → Prop := fun s t ↦ t ∈ S ∧ s ∈ t ∧ ∀ u ∈ S, s ∈ u → t ⊆ u
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  obtain ⟨n, hn, hdom, hGraph⟩ := replacement_graph_exists_on_of_definableRelation S R hR (by
    intro s hs
    have hsU : s ∈ ⋃ˢ S := hS.2 ▸ hS.1 s hs
    obtain ⟨t, ht, hst⟩ := mem_sUnion_iff.mp hsU
    obtain ⟨v, _, hv, hLeast⟩ := exists_least_ordinal_of_exists
      (fun v ↦ v ∈ S ∧ s ∈ v) (by definability) ⟨t, hκ.of_mem (hS.1 t ht), ht, hst⟩
    refine ⟨v, ⟨hv.1, hv.2, fun u hu hsu ↦ hLeast u (hκ.of_mem (hS.1 u hu)) ⟨hu, hsu⟩⟩, ?_⟩
    intro w hw
    exact subset_antisymm (hw.2.2 v hv.1 hv.2)
      (hLeast w (hκ.of_mem (hS.1 w hw.1)) ⟨hw.1, hw.2.1⟩))
  have hRange : range n ⊆ S := by
    intro t ht
    obtain ⟨s, hst⟩ := mem_range_iff.mp ht
    have hs : s ∈ S := hdom ▸ mem_domain_of_kpair_mem hst
    exact ((hGraph s hs t).mp hst).1
  have hnFun : n ∈ S ^ S := by
    simpa only [hdom] using mem_function_of_mem_function_of_subset (isFunction_iff.mp hn) hRange
  have hv : ∀ s ∈ S, R s (n ‘ s) := by
    intro s hs
    obtain ⟨t, ht, _⟩ := exists_unique_of_mem_function hnFun s hs
    rw [value_eq_of_kpair_mem hnFun ht]
    exact (hGraph s hs t).mp ht
  refine ⟨n, hnFun, ?_, fun s hs ↦ (hv s hs).2.1⟩
  intro s t u hsu htu
  have hs := (mem_of_mem_functions hnFun hsu).1
  have ht := (mem_of_mem_functions hnFun htu).1
  have hRs := (hGraph s hs u).mp hsu
  have hRt := (hGraph t ht u).mp htu
  letI : IsOrdinal s := hκ.of_mem (hS.1 s hs)
  letI : IsOrdinal t := hκ.of_mem (hS.1 t ht)
  rcases IsOrdinal.mem_trichotomy (α := s) (β := t) with hst | he | hts
  · exact (mem_irrefl t (hRs.2.2 t ht hst t hRt.2.1)).elim
  · exact he
  · exact (mem_irrefl s (hRt.2.2 s hs hts s hRs.2.1)).elim

namespace IsCompleteBooleanAlgebraOn
variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

/-- The local saturation values of an antichain cannot be strictly below
the ambient saturation and cofinal in it. Shift to the next local value,
then realize the preceding value by an antichain below that parent. -/
theorem local_saturations_not_cofinal (hAC : HasChoice V) {P L : V}
    (hP : IsBooleanAntichainOn P B m z)
    (hL : L ∈ (booleanSaturation B m c z o) ^ P)
    (hLv : ∀ p ∈ P, L ‘ p = booleanIntervalSaturation B m c z p) :
    ¬ IsCofinal (range L) (booleanSaturation B m c z o) := by
  let κ := booleanSaturation B m c z o
  let S := range L
  have hκ := booleanSaturation_isCardinal B m c z o
  intro hCof
  obtain ⟨n, hn, hni, hNext⟩ := cofinal_successor_shift hκ.1 hCof
  have hSCard : ∀ s ∈ S, IsCardinal s := by
    intro s hs
    obtain ⟨p, hp, he⟩ := function_range_preimage hL hs
    rw [← he, hLv p hp]
    exact booleanIntervalSaturation_isCardinal B m c z p
  have hSOmega : ∀ s ∈ S, (ω : V) ⊆ s := by
    intro s hs
    obtain ⟨p, hp, he⟩ := function_range_preimage hL hs
    rw [← he, hLv p hp]
    exact omega_subset_booleanIntervalSaturation B m c z p
  let C : V → V := fun s ↦ sep P (fun p ↦ L ‘ p = n ‘ s) (by definability)
  have hC : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A s : V ↦ ∀ p, p ∈ A ↔ p ∈ P ∧ L ‘ p = n ‘ s) := by definability
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  letI := hC
  obtain ⟨c₀, _, hc₀⟩ := hAC.exists_power_choiceFunction P
  let G : V → V := fun s ↦ c₀ ‘ (C s)
  have hGood : ∀ s ∈ S, G s ∈ P ∧ L ‘ (G s) = n ‘ s := by
    intro s hs
    have hns : n ‘ s ∈ S := range_subset_of_mem_function hn _ (value_mem_range hn hs)
    obtain ⟨p, hp, he⟩ := function_range_preimage hL hns
    exact mem_sep_iff.mp (hc₀ (C s) sep_subset ⟨p, mem_sep_iff.mpr ⟨hp, he⟩⟩)
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction S P G
    (by dsimp [G]; definability) (fun s hs ↦ (hGood s hs).1)
  have hgv : ∀ s ∈ S, g ‘ s = G s := fun s hs ↦ value_eq_of_kpair_mem hg ((hGraph s hs _).mpr rfl)
  have hgn : ∀ s ∈ S, booleanIntervalSaturation B m c z (g ‘ s) = n ‘ s := by
    intro s hs
    rw [hgv s hs, ← hLv _ (hGood s hs).1]
    exact (hGood s hs).2
  have hgi : Injective g := by
    intro s t p hsp htp
    have hs := (mem_of_mem_functions hg hsp).1
    have ht := (mem_of_mem_functions hg htp).1
    apply function_injective_value hn hni hs ht
    rw [← hgn s hs, ← hgn t ht, value_eq_of_kpair_mem hg hsp, value_eq_of_kpair_mem hg htp]
  have hgP := range_subset_of_mem_function hg
  have hAnti : IsBooleanAntichainOn (range g) B m z :=
    ⟨subset_trans hgP hP.1, fun hz ↦ hP.2.1 (hgP z hz),
      fun a ha b hb hab ↦ hP.2.2 a (hgP a ha) b (hgP b hb) hab⟩
  obtain ⟨A, hA, hBound, _⟩ := h.1.exists_antichain_refinement hAC
    (mem_function_of_mem_function_of_subset hg hP.1) hgi hAnti (F := identity S) (by
      intro s hs
      have hp := hgP _ (value_mem_range hg hs)
      have hpz : g ‘ s ≠ z := fun he ↦ hP.2.1 (he ▸ hp)
      have hωNext : (ω : V) ∈ n ‘ s := ordinal_subset_mem_trans IsOrdinal.ω (hSCard s hs).1
        (hSCard _ (range_subset_of_mem_function hn _ (value_mem_range hn hs))).1 (hSOmega s hs) (hNext s hs)
      have hId : (identity S) ‘ s = s := value_eq_of_kpair_mem (identity_mem_function S)
        (kpair_mem_identity_iff.mpr ⟨hs, rfl⟩)
      rw [hId]
      exact h.interval_antichain_at_least (hP.1 _ hp) hpz (hSCard s hs)
        ((hgn s hs) ▸ hNext s hs) ((hgn s hs) ▸ hωNext))
  have hCardA := hAC.card_spec A
  have hSub : κ ⊆ card A := by
    change booleanSaturation B m c z o ⊆ card A
    rw [← hCof.2]
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_sUnion_iff.mp hx
    have hId : (identity S) ‘ s = s := value_eq_of_kpair_mem (identity_mem_function S)
      (kpair_mem_identity_iff.mpr ⟨hs, rfl⟩)
    have hLE : s ≤# A := by simpa only [hId] using hBound s hs
    exact (cardLE_iff_subset_of_isCardinal (hSCard s hs) hCardA.1).mp (hLE.trans hCardA.2.ge) x hxs
  exact h.saturation_not_cardLE_antichain hA ((cardLE_of_subset hSub).trans hCardA.2.le)

/-- Erdos--Tarski regularity of saturation for infinite complete Boolean
algebras, in internal ZF with an explicit choice assumption. -/
theorem saturation_isRegular (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    IsRegular (booleanSaturation B m c z o) := by
  let κ := booleanSaturation B m c z o
  have hκ := booleanSaturation_isCardinal B m c z o
  have hωκ := omega_subset_booleanSaturation B m c z o
  have hωMem := h.omega_mem_saturation hAC hInf
  letI : IsOrdinal κ := hκ.1
  by_contra hNot
  have hLimit : IsLimitCardinal κ := by
    by_contra hn
    exact hNot (hAC.regular_of_not_limitCardinal hκ hωκ hn)
  obtain ⟨P, hP, hStable⟩ := h.exists_partition_stable hAC
  have hPCard := hAC.card_spec P
  have hPBound := h.antichain_cardLT_saturation hAC hP.1
  have hPκ : card P ∈ κ := (cardLT_iff_mem_of_isCardinal hPCard.1 hκ).mp
    ⟨hPCard.2.le.trans hPBound.1, fun he ↦ hPBound.2 (he.trans hPCard.2.le)⟩
  have hLocal : ∀ p ∈ P, booleanIntervalSaturation B m c z p ∈ κ := by
    intro p hp
    have hs := hStable p hp
    letI : IsOrdinal (booleanIntervalSaturation B m c z p) := (booleanIntervalSaturation_isCardinal B m c z p).1
    rcases IsOrdinal.subset_iff.mp (h.intervalSaturation_subset hs.1 hs.2.1) with he | hm
    · exact (hNot (he ▸ h.stable_saturation_regular hAC hs)).elim
    · exact hm
  obtain ⟨L, hL, hGraph⟩ := graph_exists_mem_function_of_definableFunction P κ
    (booleanIntervalSaturation B m c z) (by infer_instance) hLocal
  have hLv : ∀ p ∈ P, L ‘ p = booleanIntervalSaturation B m c z p := fun p hp ↦
    value_eq_of_kpair_mem hL ((hGraph p hp _).mpr rfl)
  apply h.local_saturations_not_cofinal hAC hP.1 hL hLv
  refine ⟨range_subset_of_mem_function hL, ?_⟩
  apply subset_antisymm
  · intro a ha
    obtain ⟨s, hs, has⟩ := mem_sUnion_iff.mp ha
    exact hκ.1.transitive _ (range_subset_of_mem_function hL s hs) _ has
  · intro a ha
    have hUpper : ∀ x ∈ κ, ∀ y ∈ κ, ∃ d ∈ κ, x ⊆ d ∧ y ⊆ d := by
      intro x hx y hy
      letI : IsOrdinal x := hκ.1.of_mem hx
      letI : IsOrdinal y := hκ.1.of_mem hy
      rcases IsOrdinal.subset_or_supset (α := x) (β := y) with hxy | hyx
      · exact ⟨y, hy, hxy, subset_refl y⟩
      · exact ⟨x, hx, subset_refl x, hyx⟩
    obtain ⟨d, hd, had, hPd⟩ := hUpper a ha (card P) hPκ
    obtain ⟨e, he, hde, hωe⟩ := hUpper d hd ω hωMem
    let ν := hartogs e
    have hνκ : ν ∈ κ := hLimit.hartogs_mem he
    have hν : IsCardinal ν := hartogs_isCardinal e
    have heν : e ∈ ν := ordinal_mem_hartogs (hκ.1.of_mem he)
    have heSub : e ⊆ ν := hν.1.transitive _ heν
    have hων : (ω : V) ⊆ ν := subset_trans hωe heSub
    have hPν : P ≤# ν := hPCard.2.ge.trans (cardLE_of_subset (subset_trans hPd (subset_trans hde heSub)))
    have hUnbounded : ∃ p ∈ P, ν ∈ booleanIntervalSaturation B m c z p := by
      by_contra hn
      have hBounds : ∀ p ∈ P, booleanIntervalSaturation B m c z p ⊆ ν := by
        intro p hp
        letI : IsOrdinal (booleanIntervalSaturation B m c z p) := (booleanIntervalSaturation_isCardinal B m c z p).1
        letI : IsOrdinal ν := hν.1
        rcases IsOrdinal.mem_trichotomy (α := booleanIntervalSaturation B m c z p) (β := ν) with hm | heq | hm
        · exact hν.1.transitive _ hm
        · rw [heq]
        · exact (hn ⟨p, hp, hm⟩).elim
      have hSatBound := h.saturation_subset_hartogs_of_partition_bound hAC hP hν hων hPν hBounds
      have hHκ := hLimit.hartogs_mem hνκ
      exact mem_irrefl (hartogs ν) (hSatBound _ hHκ)
    obtain ⟨p, hp, hνp⟩ := hUnbounded
    have hap : a ∈ booleanIntervalSaturation B m c z p := ordinal_subset_mem_trans
      (hκ.1.of_mem ha) hν.1 (booleanIntervalSaturation_isCardinal B m c z p).1
      (subset_trans had (subset_trans hde heSub)) hνp
    exact mem_sUnion_iff.mpr ⟨L ‘ p, value_mem_range hL hp, (hLv p hp) ▸ hap⟩

theorem saturation_regular_and_uncountable (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    IsRegular (booleanSaturation B m c z o) ∧ (ω : V) ∈ booleanSaturation B m c z o :=
  ⟨h.saturation_isRegular hAC hInf, h.omega_mem_saturation hAC hInf⟩

end IsCompleteBooleanAlgebraOn
end LO.FirstOrder.SetTheory
