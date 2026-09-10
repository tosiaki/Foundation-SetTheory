module

public import Foundation.FirstOrder.SetTheory.GCH

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The limit clause of successor/limit recursion, expressed without choosing
an enumeration of the preceding values. -/
lemma IsOrdinal.mem_succLimitRecursionValue_limit
    (a : V) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α ↔
      ∃ β ∈ α, x ∈ transfiniteRecursionValueFn (SuccLimitRecursionStep a F) β := by
  let G := SuccLimitRecursionStep a F
  have hG := succLimitRecursionStep_definable a F hF
  let r := transfiniteRecursionValueFnReplacementGraph G hG α
  have hr := transfiniteRecursionValueFnReplacementGraph_spec G hG α
  have hn : domain r ≠ ∅ := by
    change domain (transfiniteRecursionValueFnReplacementGraph G hG α) ≠ ∅
    rw [hr.2.1]
    exact hα.2.1
  have hs : ¬ ∃ β, domain r = succ β := by simpa [r, hr.2.1] using hα.2.2
  have hv : transfiniteRecursionValueFn G α = ⋃ˢ range r := by
    rw [← transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG hα.1]
    change G r = _
    simp [G, SuccLimitRecursionStep, hn, hs]
  change x ∈ transfiniteRecursionValueFn G α ↔ _
  rw [hv]
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨β, hb⟩ := mem_range_iff.mp hy
    have hβα : β ∈ α := by simpa [r, hr.2.1] using mem_domain_of_kpair_mem hb
    exact ⟨β, hβα, (hr.2.2 β hβα y).mp hb ▸ hxy⟩
  · rintro ⟨β, hβα, hx⟩
    exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr
      ⟨β, (hr.2.2 β hβα _).mpr rfl⟩, hx⟩

/-- Totalized beth recursion. In ZF, `card` may default to zero when its
argument has no initial-ordinal representative. The successor equinumerosity
theorems below require such a representative (AC suffices). GCH itself also
guarantees that the recursion never uses this default. -/
noncomputable def bethValue (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep (ω : V) (fun κ ↦ card (℘ κ))) α

instance bethValue.definable : ℒₛₑₜ-function₁[V] bethValue := by
  unfold bethValue
  apply IsOrdinal.transfiniteRecursionValueFn_definable
  apply IsOrdinal.succLimitRecursionStep_definable
  definability

@[simp] lemma bethValue_zero : bethValue (0 : V) = ω := by
  exact IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    (ω : V) (fun κ ↦ card (℘ κ)) (by definability)

@[simp] lemma bethValue_succ {α : V} (hα : IsOrdinal α) :
    bethValue (succ α) = card (℘ bethValue α) := by
  exact IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    (ω : V) (fun κ ↦ card (℘ κ)) (by definability) hα

lemma mem_bethValue_limit {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ bethValue α ↔ ∃ β ∈ α, x ∈ bethValue β :=
  IsOrdinal.mem_succLimitRecursionValue_limit (ω : V)
    (fun κ ↦ card (℘ κ)) (by definability) hα

lemma mem_alephValue_limit {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ alephValue α ↔ ∃ β ∈ α, x ∈ alephValue β :=
  IsOrdinal.mem_succLimitRecursionValue_limit (ω : V) hartogs
    hartogs.definable hα

lemma bethValue_succ_cardEQ_of_exists {α : V} (hα : IsOrdinal α)
    (h : ∃ κ, IsCardinal κ ∧ κ ≋ ℘ bethValue α) :
    bethValue (succ α) ≋ ℘ bethValue α := by
  rw [bethValue_succ hα]
  exact card_cardEQ h

lemma HasChoice.bethValue_succ_cardEQ (hAC : HasChoice V)
    {α : V} (hα : IsOrdinal α) :
    bethValue (succ α) ≋ ℘ bethValue α :=
  bethValue_succ_cardEQ_of_exists hα (hAC.exists_isCardinal_cardEQ _)

lemma HasChoice.bethValue_isCardinal (hAC : HasChoice V)
    {α : V} (hα : IsOrdinal α) : IsCardinal (bethValue α) := by
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦ IsCardinal (bethValue α)) := by definability
  have hall : ∀ α : Ordinal V, IsCardinal (bethValue α.val) := by
    refine transfinite_induction (P := fun α ↦ IsCardinal (bethValue α)) hP ?_
    intro α ih
    by_cases hz : α.val = 0
    · simpa [hz] using (isCardinal_ω (V := V))
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, hb⟩ := hs
      have ho : IsOrdinal β := α.ordinal.of_mem (by rw [hb]; simp)
      rw [hb, bethValue_succ ho]
      exact (hAC.card_spec _).1
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      obtain ⟨r, hr, hd, hv⟩ := replacement_graph_exists_on_of_definableFunction
        α.val bethValue bethValue.definable
      have hc : ∀ y ∈ range r, IsCardinal y := by
        intro y hy
        obtain ⟨β, hb⟩ := mem_range_iff.mp hy
        have hm : β ∈ α.val := hd ▸ mem_domain_of_kpair_mem hb
        rw [(hv β hm y).mp hb]
        exact ih ⟨β, α.ordinal.of_mem hm⟩ (Ordinal.lt_def.mpr hm)
      have he : bethValue α.val = ⋃ˢ range r := by
        ext x
        rw [mem_bethValue_limit hl]
        constructor
        · rintro ⟨β, hb, hx⟩
          exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr
            ⟨β, (hv β hb _).mpr rfl⟩, hx⟩
        · intro hx
          obtain ⟨y, hy, hx⟩ := mem_sUnion_iff.mp hx
          obtain ⟨β, hb⟩ := mem_range_iff.mp hy
          have hm : β ∈ α.val := hd ▸ mem_domain_of_kpair_mem hb
          exact ⟨β, hm, (hv β hm y).mp hb ▸ hx⟩
      rw [he]
      exact isCardinal_sUnion hc
  exact hall ⟨α, hα⟩

lemma HasChoice.bethValue_mem_succ (hAC : HasChoice V)
    {α : V} (hα : IsOrdinal α) : bethValue α ∈ bethValue (succ α) := by
  apply (cardLT_iff_mem_of_isCardinal (hAC.bethValue_isCardinal hα)
    (hAC.bethValue_isCardinal (IsOrdinal.succ (α := α)))).mp
  have he := hAC.bethValue_succ_cardEQ hα
  exact ⟨(cardLT_power _).1.trans he.ge,
    fun h ↦ (cardLT_power _).2 (he.ge.trans h)⟩

lemma HasChoice.bethValue_strictIncreasing (hAC : HasChoice V)
    {β α : V} (hα : IsOrdinal α) (hb : β ∈ α) :
    bethValue β ∈ bethValue α := by
  let P : V → Prop := fun α ↦ ∀ β ∈ α, bethValue β ∈ bethValue α
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have hall : ∀ α : Ordinal V, P α.val := by
    refine transfinite_induction (P := P) hP ?_
    intro α ih β hb
    by_cases hz : α.val = 0
    · simp [hz, zero_def] at hb
    by_cases hs : ∃ δ, α.val = succ δ
    · obtain ⟨δ, hd⟩ := hs
      have hm : δ ∈ α.val := by rw [hd]; simp
      have ho := α.ordinal.of_mem hm
      have hn := hAC.bethValue_mem_succ ho
      rw [hd] at hb ⊢
      rcases mem_succ_iff.mp hb with he | hb
      · simpa [he] using hn
      · exact (hAC.bethValue_isCardinal (IsOrdinal.succ (α := δ))).1.transitive _ hn _
          (ih ⟨δ, ho⟩ (Ordinal.lt_def.mpr hm) β hb)
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      exact (mem_bethValue_limit hl).mpr
        ⟨succ β, hl.succ_mem hb, hAC.bethValue_mem_succ (α.ordinal.of_mem hb)⟩
  exact hall ⟨α, hα⟩ β hb

lemma HasChoice.omega_subset_bethValue (hAC : HasChoice V)
    {α : V} (hα : IsOrdinal α) : (ω : V) ⊆ bethValue α := by
  letI : IsOrdinal α := hα
  rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with hp | hz | hn
  · have hm : (ω : V) ∈ bethValue α := by simpa using hAC.bethValue_strictIncreasing hα hp
    exact (hAC.bethValue_isCardinal hα).1.transitive _ hm
  · simp [← hz]
  · simp [zero_def] at hn

lemma HasChoice.bethValue_succ_cardEQ_two_power (hAC : HasChoice V)
    {α : V} (hα : IsOrdinal α) :
    bethValue (succ α) ≋ (2 : V) ^ bethValue α :=
  (hAC.bethValue_succ_cardEQ hα).trans (two_pow_cardEQ_power _).symm

/-- The forward implication does not require AC: GCH supplies the cardinal
representative of each power set encountered in the recursion. -/
lemma HasGCH.bethValue_eq_alephValue (hG : HasGCH V)
    {α : V} (hα : IsOrdinal α) : bethValue α = alephValue α := by
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦ bethValue α = alephValue α) := by definability
  have hall : ∀ α : Ordinal V, bethValue α.val = alephValue α.val := by
    refine transfinite_induction (P := fun α ↦ bethValue α = alephValue α) hP ?_
    intro α ih
    by_cases hz : α.val = 0
    · simp [hz]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, hb⟩ := hs
      have hm : β ∈ α.val := by rw [hb]; simp
      have ho : IsOrdinal β := α.ordinal.of_mem hm
      rw [hb, bethValue_succ ho, alephValue_succ β ho,
        ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hm)]
      exact card_eq_of_cardinal_equinumerous (hartogs_isCardinal _)
        (hG _ (alephValue_isCardinal ho) (omega_subset_alephValue ho))
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      ext x
      rw [mem_bethValue_limit hl, mem_alephValue_limit hl]
      have he : ∀ β ∈ α.val, bethValue β = alephValue β := by
        intro β hb
        exact ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      constructor <;> rintro ⟨β, hb, hx⟩
      · exact ⟨β, hb, he β hb ▸ hx⟩
      · exact ⟨β, hb, (he β hb).symm ▸ hx⟩
  exact hall ⟨α, hα⟩

/-- Equality of the two ordinal-indexed recursions characterizes GCH in ZF.
In the reverse direction, nonzero aleph successors rule out `card`'s default. -/
theorem hasGCH_iff_bethValue_eq_alephValue :
    HasGCH V ↔ ∀ α : V, IsOrdinal α → bethValue α = alephValue α := by
  constructor
  · exact fun h α hα ↦ h.bethValue_eq_alephValue hα
  · intro he κ hκ hω
    obtain ⟨α, rfl⟩ := exists_alephValue_eq_of_isCardinal_of_ω_subset hκ hω
    have hs := he (succ α.val) (IsOrdinal.succ (α := α.val))
    rw [bethValue_succ α.ordinal, alephValue_succ α.val α.ordinal, he α.val α.ordinal] at hs
    rcases (card_eq_iff (℘ alephValue α.val) (hartogs (alephValue α.val))).mp hs.symm with h | h
    · exact h.2.symm
    · have hm := (hartogs_least_cardinal_above_of_isCardinal
        (alephValue_isCardinal α.ordinal)).2.1
      rw [h.2] at hm
      exact (not_mem_empty hm).elim

lemma HasGCH.bethValue_isCardinal (hG : HasGCH V)
    {α : V} (hα : IsOrdinal α) : IsCardinal (bethValue α) := by
  rw [hG.bethValue_eq_alephValue hα]
  exact alephValue_isCardinal hα

lemma HasGCH.bethValue_succ_cardEQ (hG : HasGCH V)
    {α : V} (hα : IsOrdinal α) : bethValue (succ α) ≋ ℘ bethValue α := by
  rw [hG.bethValue_eq_alephValue (IsOrdinal.succ (α := α)),
    hG.bethValue_eq_alephValue hα, alephValue_succ α hα]
  exact (hG _ (alephValue_isCardinal hα) (omega_subset_alephValue hα)).symm

theorem models_GCH_iff_bethValue_eq_alephValue :
    V ⊧ₘ* 𝗚𝗖𝗛 ↔ ∀ α : V, IsOrdinal α → bethValue α = alephValue α :=
  models_GCH_iff.trans hasGCH_iff_bethValue_eq_alephValue

end LO.FirstOrder.SetTheory
