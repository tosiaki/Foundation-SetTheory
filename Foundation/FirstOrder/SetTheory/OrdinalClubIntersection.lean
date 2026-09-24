module

public import Foundation.FirstOrder.SetTheory.OrdinalClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def clubPointsAbove (C x : V) : V := sep C (fun y ↦ x ∈ y) (by definability)

instance clubPointsAbove.definable : ℒₛₑₜ-function₂[V] clubPointsAbove := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H C x : V ↦ ∀ y, y ∈ H ↔ y ∈ C ∧ x ∈ y) := by definability
  apply hd.of_iff
  intro v
  change v 0 = clubPointsAbove (v 1) (v 2) ↔ _
  simp only [clubPointsAbove, mem_ext_iff, mem_sep_iff]

/-- The least member of C strictly above x, when such a member exists. -/
noncomputable def nextClubPoint (C x : V) : V := ⋂ˢ clubPointsAbove C x

instance nextClubPoint.definable : ℒₛₑₜ-function₂[V] nextClubPoint := by
  unfold nextClubPoint
  exact Language.DefinableFunction₁.comp (F := sInter)
    (Language.DefinableFunction₂.comp (F := clubPointsAbove) (by definability) (by definability))

theorem IsUnboundedInOrdinal.next_spec {C κ x : V} (hC : IsUnboundedInOrdinal C κ)
    (hx : x ∈ κ) : nextClubPoint C x ∈ C ∧ x ∈ nextClubPoint C x := by
  have hne : IsNonempty (sep C (fun y ↦ x ∈ y) (by definability)) := by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hC.2.2.symm ▸ hx)
    exact ⟨y, mem_sep_iff.mpr ⟨hy, hxy⟩⟩
  letI := hne
  exact mem_sep_iff.mp (IsOrdinal.sInter_mem (fun y hy ↦
    hC.1.of_mem (hC.2.1 y (mem_sep_iff.mp hy).1)))

noncomputable def clubAlternatingStep (C D x : V) : V := nextClubPoint D (nextClubPoint C x)

instance clubAlternatingStep.definable : ℒₛₑₜ-function₃[V] clubAlternatingStep := by
  unfold clubAlternatingStep
  exact Language.DefinableFunction₂.comp (F := nextClubPoint) (by definability)
    (Language.DefinableFunction₂.comp (F := nextClubPoint) (by definability) (by definability))

variable [V ⊧ₘ* 𝗭𝗙]

noncomputable def clubAlternatingValue (C D x n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep x (clubAlternatingStep C D)) n

instance clubAlternatingValue_definable (C D x : V) :
    ℒₛₑₜ-function₁[V] (clubAlternatingValue C D x) := by
  apply IsOrdinal.transfiniteRecursionValueFn_definable
  exact IsOrdinal.succLimitRecursionStep_definable _ _ (by definability)

theorem clubAlternatingValue_zero (C D x : V) : clubAlternatingValue C D x 0 = x := by
  unfold clubAlternatingValue
  exact IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn _ _ (by definability)

theorem clubAlternatingValue_succ (C D x : V) {n : V} (hn : n ∈ (ω : V)) :
    clubAlternatingValue C D x (succ n) = clubAlternatingStep C D (clubAlternatingValue C D x n) := by
  unfold clubAlternatingValue
  exact IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn _ _
    (by definability) (IsOrdinal.nat hn)

theorem exists_clubAlternatingSequence {C D κ x : V}
    (hC : IsUnboundedInOrdinal C κ) (hD : IsUnboundedInOrdinal D κ) (hx : x ∈ κ) :
    ∃ f ∈ κ ^ (ω : V), f ‘ 0 = x ∧ ∀ n ∈ (ω : V),
      f ‘ (succ n) = clubAlternatingStep C D (f ‘ n) := by
  have hStep (y : V) (hy : y ∈ κ) : clubAlternatingStep C D y ∈ κ :=
    hD.2.1 _ (hD.next_spec (hC.2.1 _ (hC.next_spec hy).1)).1
  have hInv : ∀ n ∈ (ω : V), clubAlternatingValue C D x n ∈ κ := by
    apply naturalNumber_induction (P := fun n ↦ clubAlternatingValue C D x n ∈ κ)
      (by definability)
    · simpa [clubAlternatingValue_zero] using hx
    · intro n hn ih
      rw [clubAlternatingValue_succ C D x hn]
      exact hStep _ ih
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) κ
    (clubAlternatingValue C D x) (by infer_instance) hInv
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = clubAlternatingValue C D x n :=
    value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hv 0 zero_mem_ω, clubAlternatingValue_zero]
  · intro n hn
    rw [hv (succ n) (ω_succ_closed hn), hv n hn, clubAlternatingValue_succ C D x hn]

/-- Two clubs have arbitrarily large common members, by a canonical omega recursion.
Regularity bounds the supremum. No AC or dependent choice is used. -/
theorem IsClubInOrdinal.inter_above {C D κ x : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hx : x ∈ κ) : ∃ δ ∈ C ∩ D, x ∈ δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hC.2 hD.2 hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hcn (n : V) (hn : n ∈ (ω : V)) := hC.2.next_spec (hfn n hn)
  have hdn (n : V) (hn : n ∈ (ω : V)) := hD.2.next_spec (hC.1.2.1 _ (hcn n hn).1)
  have hcs (n : V) (hn : n ∈ (ω : V)) : nextClubPoint C (f ‘ n) ∈ f ‘ (succ n) := by
    rw [hfs n hn]
    exact (hdn n hn).2
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hcs n hn) _ (hcn n hn).2
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := by
    intro he
    have hh := he ▸ hxδ
    simpa [zero_def] using hh
  have hLimC : IsOrdinalLimitPoint C δ := by
    refine ⟨hδord, hδne, subset_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf hny).1
      have he := value_eq_of_kpair_mem hf hny
      rw [← he] at hzy
      have hcδ := hδord.transitive _ (hfδ (succ n) (ω_succ_closed hn)) _ (hcs n hn)
      exact mem_sUnion_iff.mpr ⟨nextClubPoint C (f ‘ n),
        mem_inter_iff.mpr ⟨(hcn n hn).1, hcδ⟩,
        (hκ.1.of_mem (hC.1.2.1 _ (hcn n hn).1)).transitive _ (hcn n hn).2 z hzy⟩
  have hLimD : IsOrdinalLimitPoint D δ := by
    refine ⟨hδord, hδne, subset_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf hny).1
      have he := value_eq_of_kpair_mem hf hny
      rw [← he] at hzy
      have hsD : f ‘ (succ n) ∈ D := by rw [hfs n hn]; exact (hdn n hn).1
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ n),
        mem_inter_iff.mpr ⟨hsD, hfδ (succ n) (ω_succ_closed hn)⟩,
        (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hGrow n hn) z hzy⟩
  exact ⟨δ, mem_inter_iff.mpr ⟨hC.1.2.2 δ hδκ hLimC, hD.1.2.2 δ hδκ hLimD⟩, hxδ⟩

theorem IsClubInOrdinal.inter {C D κ : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (C ∩ D) κ := by
  refine ⟨hC.1.inter hD.1, hκ.1, (hC.1.inter hD.1).2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (hC.1.2.1 y (mem_inter_iff.mp hy).1) x hxy
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := hC.inter_above hD hκ hreg hω hx
    exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩

end LO.FirstOrder.SetTheory
