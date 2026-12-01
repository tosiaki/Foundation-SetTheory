module

public import Foundation.FirstOrder.SetTheory.BooleanUniverseHierarchy
public import Foundation.FirstOrder.SetTheory.BooleanValuedLogic

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Boolean-Valued Equality and Congruence Axioms for `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in `ZF` (`[V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]`), we prove
that the mutually recursive valuations `vbEqVal` (`‖x = y‖`) and `vbMemVal` (`‖x ∈ y‖`) on `V^B`
satisfy all four Boolean-valued structure axioms:
1. **Symmetry** (`vbEqVal_symm`): `‖x = y‖ = ‖y = x‖`.
2. **Reflexivity** (`vbEqVal_refl`): `‖x = x‖ = o`, proved by ordinal induction on `vbRank B x`
   simultaneously with `vbMemVal_ge_val` (`∀ t ∈ dom x, x(t) ≤_B ‖t ∈ x‖`).
3. **Simultaneous triple induction** (`vb_triple_inequalities`): by nested ordinal induction on the
   descending-sorted rank triple `(μ₁, μ₂, μ₃)` of `(vbRank B x, vbRank B y, vbRank B w)`:
   - **(1) Transitivity** (`vbEqVal_trans`): `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖` (using (3) & IH),
   - **(2) Left congruence** (`vbMemVal_congr_left`): `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖`
     (using (1) & IH & least upper bounds),
   - **(3) Right congruence** (`vbMemVal_congr_right`): `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖`
     (using (2) & IH & least upper bounds).
4. **4-variable congruence** (`vbMemVal_congr`):
   `‖x ∈ y‖ ∧ ‖x' = x‖ ∧ ‖y' = y‖ ≤_B ‖x' ∈ y'‖`.
5. **Stage-wise Boolean-valued structures** (`vbStage_isBooleanValuedStructureOn`): for every
   ordinal `α`, restricting `vbEqVal` and `vbMemVal` to `vbStage B α ×ˢ vbStage B α` yields a
   literal set-sized `IsBooleanValuedStructureOn`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Residuation Helpers for `vbSubVal`, `vbEqVal`, and `vbMemVal` -/

theorem meet_vbEqVal_val_le_vbMemVal_left {B j m c z o x y t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ht : t ∈ domain x) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, x ‘ t⟩ₖ, vbMemVal B j m c z t y⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have htV := inBooleanUniverse_of_mem_domain hx ht
  have hSubXY := vbSubVal_mem hComp hx hy
  have hSubYX := vbSubVal_mem hComp hy hx
  have hValB := vbVal_mem_carrier hx ht
  have hMemB := vbMemVal_mem hComp htV hy
  have hEqLeSub : ⟨vbEqVal B j m c z x y, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
    rw [vbEqVal_eq_meet_sub hComp hx hy]
    exact hB.meet_le_left hSubXY hSubYX
  have hSubLe : ⟨vbSubVal B j m c z x y,
      j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
    (vbSubVal_isFamilyMeet hComp hx hy).2.1 t ht
  have hEqLe := hB.order_trans (vbEqVal_mem hComp hx hy) hSubXY
    (hB.join_mem (hB.compl_mem hValB) hMemB) hEqLeSub hSubLe
  exact (hB.meet_le_iff_le_compl_join_right (vbEqVal_mem hComp hx hy) hValB hMemB).mpr hEqLe

theorem meet_vbEqVal_val_le_vbMemVal_right {B j m c z o x y s : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hs : s ∈ domain y) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, y ‘ s⟩ₖ, vbMemVal B j m c z s x⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hsV := inBooleanUniverse_of_mem_domain hy hs
  have hSubXY := vbSubVal_mem hComp hx hy
  have hSubYX := vbSubVal_mem hComp hy hx
  have hValB := vbVal_mem_carrier hy hs
  have hMemB := vbMemVal_mem hComp hsV hx
  have hEqLeSub : ⟨vbEqVal B j m c z x y, vbSubVal B j m c z y x⟩ₖ ∈ booleanOrder B m c z := by
    rw [vbEqVal_eq_meet_sub hComp hx hy]
    exact hB.meet_le_right hSubXY hSubYX
  have hSubLe : ⟨vbSubVal B j m c z y x,
      j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
    (vbSubVal_isFamilyMeet hComp hy hx).2.1 s hs
  have hEqLe := hB.order_trans (vbEqVal_mem hComp hx hy) hSubYX
    (hB.join_mem (hB.compl_mem hValB) hMemB) hEqLeSub hSubLe
  exact (hB.meet_le_iff_le_compl_join_right (vbEqVal_mem hComp hx hy) hValB hMemB).mpr hEqLe

theorem le_vbSubVal_of_meet_val_le {B j m c z o x y d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hd : d ∈ B)
    (hAll : ∀ t ∈ domain x,
      ⟨m ‘ ⟨d, x ‘ t⟩ₖ, vbMemVal B j m c z t y⟩ₖ ∈ booleanOrder B m c z) :
    ⟨d, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  apply (vbSubVal_isFamilyMeet hComp hx hy).2.2 d hd
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hx ht
  dsimp only
  exact (hB.meet_le_iff_le_compl_join_right hd (vbVal_mem_carrier hx ht)
    (vbMemVal_mem hComp htV hy)).mp (hAll t ht)

/-- Least-upper-bound elimination for `‖x ∈ y‖ ∧ a ≤_B d`: it suffices to check
`(‖x = t‖ ∧ y(t)) ∧ a ≤_B d` for every `t ∈ dom y`. -/
theorem meet_vbMemVal_le_of_domain {B j m c z o x y a d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ha : a ∈ B) (hd : d ∈ B)
    (hAll : ∀ t ∈ domain y,
      ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ, a⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z) :
    ⟨m ‘ ⟨vbMemVal B j m c z x y, a⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  apply (hB.meet_le_iff_le_compl_join_right (vbMemVal_mem hComp hx hy) ha hd).mpr
  apply (vbMemVal_isFamilyJoin hComp hx hy).2.2 _ (hB.join_mem (hB.compl_mem ha) hd)
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hy ht
  have hTermB := hB.meet_mem (vbEqVal_mem hComp hx htV) (vbVal_mem_carrier hy ht)
  dsimp only
  exact (hB.meet_le_iff_le_compl_join_right hTermB ha hd).mp (hAll t ht)

/-! ### Part 1: Symmetry and Reflexivity -/

/-- Symmetry of Boolean equality in `V^B`: `‖x = y‖^B = ‖y = x‖^B`. -/
theorem vbEqVal_symm {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbEqVal B j m c z x y = vbEqVal B j m c z y x := by
  rw [vbEqVal_eq_meet_sub hComp hx hy, vbEqVal_eq_meet_sub hComp hy hx]
  exact hComp.1.meet_comm (vbSubVal_mem hComp hx hy) (vbSubVal_mem hComp hy hx)

private def VBReflLevel (B j m c z o O α : V) : Prop :=
  ∀ x : V, InBooleanUniverse B x → vbRank B x = α →
    vbEqVal B j m c z x x = o ∧
    ∀ t ∈ domain x, ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ O

private instance VBReflLevel.definable (B j m c z o O : V) :
    ℒₛₑₜ-predicate[V] (VBReflLevel B j m c z o O) := by
  letI := InBooleanUniverse.definable B
  letI := vbRank.definable B
  letI := vbEqVal.definable B j m c z
  letI := vbMemVal.definable B j m c z
  unfold VBReflLevel
  definability

/-- Simultaneous induction for reflexivity (`‖x = x‖^B = o`) and the domain lower bound
(`∀ t ∈ dom x, x(t) ≤_B ‖t ∈ x‖^B`). -/
theorem vbEqVal_refl_and_val_le_mem {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ x : V, InBooleanUniverse B x →
      vbEqVal B j m c z x x = o ∧
      ∀ t ∈ domain x, ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hOrd : ∀ α : Ordinal V, VBReflLevel B j m c z o (booleanOrder B m c z) α.val := by
    apply transfinite_induction
      (P := VBReflLevel B j m c z o (booleanOrder B m c z))
      (VBReflLevel.definable B j m c z o (booleanOrder B m c z))
    intro α ih x hx hRank
    have hGe : ∀ t ∈ domain x, ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z := by
      intro t ht
      have htV := inBooleanUniverse_of_mem_domain hx ht
      have hRankT : IsOrdinal (vbRank B t) := vbRank_isOrdinal B t
      have hlt : vbRank B t ∈ α.val := hRank ▸ vbRank_lt_of_mem_domain hx ht
      have hReflT : vbEqVal B j m c z t t = o :=
        (ih (IsOrdinal.toOrdinal (vbRank B t)) (Ordinal.lt_def.mpr (by simpa using hlt))
          t htV rfl).1
      have hLe := meet_eq_val_le_vbMemVal hComp htV hx ht
      rw [hReflT, hB.meet_comm hB.one_mem (vbVal_mem_carrier hx ht),
        hB.meet_one (vbVal_mem_carrier hx ht)] at hLe
      exact hLe
    have hSubOne : vbSubVal B j m c z x x = o := by
      apply hB.eq_one_of_one_le (vbSubVal_mem hComp hx hx)
      apply le_vbSubVal_of_meet_val_le hComp hx hx hB.one_mem
      intro t ht
      rw [hB.meet_comm hB.one_mem (vbVal_mem_carrier hx ht),
        hB.meet_one (vbVal_mem_carrier hx ht)]
      exact hGe t ht
    refine ⟨?_, hGe⟩
    rw [vbEqVal_eq_meet_sub hComp hx hx, hSubOne, hB.meet_self hB.one_mem]
  intro x hx
  have hRankX : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
  exact hOrd (IsOrdinal.toOrdinal (vbRank B x)) x hx rfl

/-- Reflexivity of Boolean equality in `V^B`: `‖x = x‖^B = o`. -/
theorem vbEqVal_refl {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbEqVal B j m c z x x = o :=
  (vbEqVal_refl_and_val_le_mem hComp x hx).1

/-- Every element `t ∈ dom x` satisfies `x(t) ≤_B ‖t ∈ x‖^B`. -/
theorem vbMemVal_ge_val {B j m c z o x t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (ht : t ∈ domain x) :
    ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z :=
  (vbEqVal_refl_and_val_le_mem hComp x hx).2 t ht

/-! ### Part 2: Descending-Sorted Ordinal Triples for Symmetric Triple Induction -/

/-- Minimum of two ordinals, realized as intersection. -/
noncomputable def ordinalMin (α β : V) : V := α ∩ β

omit [V ⊧ₘ* 𝗭𝗙] in
instance ordinalMin.definable : ℒₛₑₜ-function₂[V] ordinalMin := by
  simpa [ordinalMin] using (inter.definable (V := V) : ℒₛₑₜ-function₂[V] Inter.inter)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMin_eq_left_of_subset {α β : V} (h : α ⊆ β) : ordinalMin α β = α := by
  ext u
  simp only [ordinalMin, mem_inter_iff]
  exact ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, h u hu⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMin_eq_right_of_subset {α β : V} (h : β ⊆ α) : ordinalMin α β = β := by
  ext u
  simp only [ordinalMin, mem_inter_iff]
  exact ⟨fun hu ↦ hu.2, fun hu ↦ ⟨h u hu, hu⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMax_eq_left {α β : V} (h : β ⊆ α) : ordinalMax α β = α :=
  union_eq_iff_right.mpr h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMax_eq_right {α β : V} (h : α ⊆ β) : ordinalMax α β = β :=
  union_eq_iff_left.mpr h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem ordinalMin_isOrdinal {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    IsOrdinal (ordinalMin α β) := by
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · rwa [ordinalMin_eq_left_of_subset h]
  · rwa [ordinalMin_eq_right_of_subset h]

/-- Largest of three ordinals. -/
noncomputable def ordinalTripleMax (α β γ : V) : V := ordinalMax α (ordinalMax β γ)

/-- Middle of three ordinals. -/
noncomputable def ordinalTripleMid (α β γ : V) : V :=
  ordinalMin (ordinalMax α β) (ordinalMax (ordinalMin α β) γ)

/-- Smallest of three ordinals. -/
noncomputable def ordinalTripleMin (α β γ : V) : V := ordinalMin α (ordinalMin β γ)

omit [V ⊧ₘ* 𝗭𝗙] in
instance ordinalTripleMax.definable : ℒₛₑₜ-function₃[V] ordinalTripleMax := by
  unfold ordinalTripleMax; definability

omit [V ⊧ₘ* 𝗭𝗙] in
instance ordinalTripleMid.definable : ℒₛₑₜ-function₃[V] ordinalTripleMid := by
  unfold ordinalTripleMid; definability

omit [V ⊧ₘ* 𝗭𝗙] in
instance ordinalTripleMin.definable : ℒₛₑₜ-function₃[V] ordinalTripleMin := by
  unfold ordinalTripleMin; definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalTripleMax_isOrdinal {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) :
    IsOrdinal (ordinalTripleMax α β γ) :=
  ordinalMax_isOrdinal hα (ordinalMax_isOrdinal hβ hγ)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalTripleMid_isOrdinal {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) :
    IsOrdinal (ordinalTripleMid α β γ) :=
  ordinalMin_isOrdinal (ordinalMax_isOrdinal hα hβ)
    (ordinalMax_isOrdinal (ordinalMin_isOrdinal hα hβ) hγ)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalTripleMin_isOrdinal {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) :
    IsOrdinal (ordinalTripleMin α β γ) :=
  ordinalMin_isOrdinal hα (ordinalMin_isOrdinal hβ hγ)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalTripleSorted_swap12 (α β γ : V) :
    ordinalTripleMax α β γ = ordinalTripleMax β α γ ∧
    ordinalTripleMid α β γ = ordinalTripleMid β α γ ∧
    ordinalTripleMin α β γ = ordinalTripleMin β α γ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ordinalTripleMax ordinalMax
    ext u; simp only [mem_union_iff]; tauto
  · unfold ordinalTripleMid ordinalMax ordinalMin
    ext u; simp only [mem_inter_iff, mem_union_iff]; tauto
  · unfold ordinalTripleMin ordinalMin
    ext u; simp only [mem_inter_iff]; tauto

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalTripleSorted_swap23 (α β γ : V) :
    ordinalTripleMax α β γ = ordinalTripleMax α γ β ∧
    ordinalTripleMid α β γ = ordinalTripleMid α γ β ∧
    ordinalTripleMin α β γ = ordinalTripleMin α γ β := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ordinalTripleMax ordinalMax
    ext u; simp only [mem_union_iff]; tauto
  · unfold ordinalTripleMid ordinalMax ordinalMin
    ext u; simp only [mem_inter_iff, mem_union_iff]; tauto
  · unfold ordinalTripleMin ordinalMin
    ext u; simp only [mem_inter_iff]; tauto

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalTripleSorted_of_ordered {a b c : V}
    (hab : b ⊆ a) (hbc : c ⊆ b) :
    ordinalTripleMax a b c = a ∧
    ordinalTripleMid a b c = b ∧
    ordinalTripleMin a b c = c := by
  have hac : c ⊆ a := subset_trans hbc hab
  refine ⟨?_, ?_, ?_⟩
  · unfold ordinalTripleMax
    rw [ordinalMax_eq_left hbc, ordinalMax_eq_left hab]
  · unfold ordinalTripleMid
    rw [ordinalMax_eq_left hab, ordinalMin_eq_right_of_subset hab,
      ordinalMax_eq_left hbc, ordinalMin_eq_right_of_subset hab]
  · unfold ordinalTripleMin
    rw [ordinalMin_eq_right_of_subset hbc, ordinalMin_eq_right_of_subset hac]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinalMax_lt_of_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαγ : α ∈ γ) (hβγ : β ∈ γ) :
    ordinalMax α β ∈ γ := by
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · rwa [ordinalMax_eq_right h]
  · rwa [ordinalMax_eq_left h]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Strictly decreasing the first ordinal of a triple strictly decreases its descending-sorted
triple in `OrdinalLex3`. -/
private theorem ordinalTripleSorted_lt_of_fst {α' α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) (hα' : α' ∈ α) :
    OrdinalLex3
      (ordinalTripleMax α' β γ) (ordinalTripleMid α' β γ) (ordinalTripleMin α' β γ)
      (ordinalTripleMax α β γ) (ordinalTripleMid α β γ) (ordinalTripleMin α β γ) := by
  have hα'Ord : IsOrdinal α' := hα.of_mem hα'
  -- WLOG `γ ⊆ β` by `ordinalTripleSorted_swap23`.
  suffices hWlog : ∀ {u v : V}, IsOrdinal u → IsOrdinal v → v ⊆ u →
      OrdinalLex3
        (ordinalTripleMax α' u v) (ordinalTripleMid α' u v) (ordinalTripleMin α' u v)
        (ordinalTripleMax α u v) (ordinalTripleMid α u v) (ordinalTripleMin α u v) by
    rcases IsOrdinal.subset_or_supset (α := β) (β := γ) with hβγ | hγβ
    · obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap23 α' β γ
      obtain ⟨h4, h5, h6⟩ := ordinalTripleSorted_swap23 α β γ
      rw [h1, h2, h3, h4, h5, h6]
      exact hWlog hγ hβ hβγ
    · exact hWlog hβ hγ hγβ
  intro u v hu hv hvu
  rcases IsOrdinal.mem_trichotomy (α := u) (β := α) with huα | huEq | hαu
  · -- Case 1: `v ⊆ u < α` -> sorted of `(α, u, v)` is `(α, u, v)`, and `Max(α', u, v) < α`.
    have huSub : u ⊆ α := (IsOrdinal.subset_iff (α := u) (β := α)).mpr (Or.inr huα)
    obtain ⟨hMax, _, _⟩ := ordinalTripleSorted_of_ordered huSub hvu
    rw [hMax]
    left
    unfold ordinalTripleMax
    rw [ordinalMax_eq_left hvu]
    exact ordinalMax_lt_of_lt hα'Ord hu hα' huα
  · -- Case 2: `α = u ≥ v` -> sorted of `(α, α, v)` is `(α, α, v)`; `α' < α`.
    subst u
    obtain ⟨hMax, hMid, hMin⟩ := ordinalTripleSorted_of_ordered (subset_refl α) hvu
    rw [hMax, hMid, hMin]
    have hα'Sub : α' ⊆ α := (IsOrdinal.subset_iff (α := α') (β := α)).mpr (Or.inr hα')
    -- Compare `α'` vs `v`.
    rcases IsOrdinal.subset_or_supset (α := α') (β := v) with hα'v | hvα'
    · obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α' α v
      obtain ⟨h4, h5, h6⟩ := ordinalTripleSorted_swap23 α α' v
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hvu hα'v
      rw [h1, h2, h3, h4, h5, h6, hMax', hMid', hMin']
      rcases (IsOrdinal.subset_iff (α := v) (β := α)).mp hvu with rfl | hvα
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hα'⟩⟩
      · exact Or.inr ⟨rfl, Or.inl hvα⟩
    · obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α' α v
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hα'Sub hvα'
      rw [h1, h2, h3, hMax', hMid', hMin']
      exact Or.inr ⟨rfl, Or.inl hα'⟩
  · -- Case 3: `α < u`, with `v ⊆ u`.
    have hαSubU : α ⊆ u := (IsOrdinal.subset_iff (α := α) (β := u)).mpr (Or.inr hαu)
    have hα'u : α' ∈ u := hu.toIsTransitive.transitive α hαu α' hα'
    have hα'SubU : α' ⊆ u := (IsOrdinal.subset_iff (α := α') (β := u)).mpr (Or.inr hα'u)
    rcases IsOrdinal.mem_trichotomy (α := v) (β := α) with hvα | hvEq | hαv
    · -- Subcase 3a: `v < α < u` -> sorted of `(α, u, v)` is `(u, α, v)`, and `Max' = u`, `Mid' = max(α', v) < α`.
      have hvSubα : v ⊆ α := (IsOrdinal.subset_iff (α := v) (β := α)).mpr (Or.inr hvα)
      obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α u v
      obtain ⟨hMax, hMid, _⟩ := ordinalTripleSorted_of_ordered hαSubU hvSubα
      rw [h1, h2, h3, hMax, hMid]
      rcases IsOrdinal.subset_or_supset (α := α') (β := v) with hα'v | hvα'
      · obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u v
        obtain ⟨t1, t2, t3⟩ := ordinalTripleSorted_swap23 u α' v
        obtain ⟨hMax', hMid', _⟩ := ordinalTripleSorted_of_ordered hvu hα'v
        rw [s1, s2, s3, t1, t2, t3, hMax', hMid']
        exact Or.inr ⟨rfl, Or.inl hvα⟩
      · obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u v
        obtain ⟨hMax', hMid', _⟩ := ordinalTripleSorted_of_ordered hα'SubU hvα'
        rw [s1, s2, s3, hMax', hMid']
        exact Or.inr ⟨rfl, Or.inl hα'⟩
    · -- Subcase 3b: `α = v < u` -> sorted of `(α, u, α)` is `(u, α, α)`, and `(α', u, α)` has `(u, α, α')`.
      subst v
      obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α u α
      obtain ⟨hMax, hMid, hMin⟩ := ordinalTripleSorted_of_ordered hαSubU (subset_refl α)
      have hα'Subα : α' ⊆ α := (IsOrdinal.subset_iff (α := α') (β := α)).mpr (Or.inr hα')
      obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u α
      obtain ⟨t1, t2, t3⟩ := ordinalTripleSorted_swap23 u α' α
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hαSubU hα'Subα
      rw [h1, h2, h3, hMax, hMid, hMin, s1, s2, s3, t1, t2, t3, hMax', hMid', hMin']
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, hα'⟩⟩
    · -- Subcase 3c: `α' < α < v ≤ u` -> sorted of `(α, u, v)` is `(u, v, α)`, `(α', u, v)` is `(u, v, α')`.
      have hαSubV : α ⊆ v := (IsOrdinal.subset_iff (α := α) (β := v)).mpr (Or.inr hαv)
      have hα'v : α' ∈ v := hv.toIsTransitive.transitive α hαv α' hα'
      have hα'SubV : α' ⊆ v := (IsOrdinal.subset_iff (α := α') (β := v)).mpr (Or.inr hα'v)
      obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α u v
      obtain ⟨h4, h5, h6⟩ := ordinalTripleSorted_swap23 u α v
      obtain ⟨hMax, hMid, hMin⟩ := ordinalTripleSorted_of_ordered hvu hαSubV
      obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u v
      obtain ⟨s4, s5, s6⟩ := ordinalTripleSorted_swap23 u α' v
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hvu hα'SubV
      rw [h1, h2, h3, h4, h5, h6, hMax, hMid, hMin, s1, s2, s3, s4, s5, s6, hMax', hMid', hMin']
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, hα'⟩⟩

/-! ### Part 3: Simultaneous Triple Induction for Transitivity & Congruence -/

private def VBTripleProp (B j m c z O x y w : V) : Prop :=
  InBooleanUniverse B x → InBooleanUniverse B y → InBooleanUniverse B w →
    ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, vbEqVal B j m c z x w⟩ₖ ∈ O ∧
    ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x w⟩ₖ, vbMemVal B j m c z w y⟩ₖ ∈ O ∧
    ⟨m ‘ ⟨vbMemVal B j m c z y x, vbEqVal B j m c z x w⟩ₖ, vbMemVal B j m c z y w⟩ₖ ∈ O

private instance VBTripleProp.definable (B j m c z O : V) :
    ℒₛₑₜ-relation₃[V] (VBTripleProp B j m c z O) := by
  letI := InBooleanUniverse.definable B
  letI := vbEqVal.definable B j m c z
  letI := vbMemVal.definable B j m c z
  unfold VBTripleProp
  definability

private def VBTripleLevel3 (B j m c z O μ₁ μ₂ μ₃ : V) : Prop :=
  ∀ x y w : V,
    ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w) = μ₁ →
    ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w) = μ₂ →
    ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w) = μ₃ →
    VBTripleProp B j m c z O x y w

private instance VBTripleLevel3.definable (B j m c z O : V) :
    ℒₛₑₜ-relation₃[V] (VBTripleLevel3 B j m c z O) := by
  letI := vbRank.definable B
  letI := VBTripleProp.definable B j m c z O
  unfold VBTripleLevel3
  definability

private theorem VBTripleLevel3.definable_pred (B j m c z O μ₁ μ₂ : V) :
    ℒₛₑₜ-predicate[V] (VBTripleLevel3 B j m c z O μ₁ μ₂) := by
  letI := VBTripleLevel3.definable B j m c z O
  definability

private def VBTripleLevel2 (B j m c z O μ₁ μ₂ : V) : Prop :=
  ∀ μ₃ : V, IsOrdinal μ₃ → VBTripleLevel3 B j m c z O μ₁ μ₂ μ₃

private instance VBTripleLevel2.definable (B j m c z O : V) :
    ℒₛₑₜ-relation[V] (VBTripleLevel2 B j m c z O) := by
  letI := VBTripleLevel3.definable B j m c z O
  unfold VBTripleLevel2
  definability

private theorem VBTripleLevel2.definable_pred (B j m c z O μ₁ : V) :
    ℒₛₑₜ-predicate[V] (VBTripleLevel2 B j m c z O μ₁) := by
  letI := VBTripleLevel2.definable B j m c z O
  definability

private def VBTripleLevel1 (B j m c z O μ₁ : V) : Prop :=
  ∀ μ₂ : V, IsOrdinal μ₂ → VBTripleLevel2 B j m c z O μ₁ μ₂

private instance VBTripleLevel1.definable (B j m c z O : V) :
    ℒₛₑₜ-predicate[V] (VBTripleLevel1 B j m c z O) := by
  letI := VBTripleLevel2.definable B j m c z O
  unfold VBTripleLevel1
  definability

/-- **Simultaneous triple induction** establishing transitivity of `‖· = ·‖` and left/right
congruence of `‖· ∈ ·‖` on `V^B`:
1. `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖`,
2. `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖`,
3. `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖`. -/
theorem vb_triple_inequalities {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ x y w : V, InBooleanUniverse B x → InBooleanUniverse B y → InBooleanUniverse B w →
      ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ,
        vbEqVal B j m c z x w⟩ₖ ∈ booleanOrder B m c z ∧
      ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x w⟩ₖ,
        vbMemVal B j m c z w y⟩ₖ ∈ booleanOrder B m c z ∧
      ⟨m ‘ ⟨vbMemVal B j m c z y x, vbEqVal B j m c z x w⟩ₖ,
        vbMemVal B j m c z y w⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hMain : ∀ μ₁ : Ordinal V, VBTripleLevel1 B j m c z (booleanOrder B m c z) μ₁.val := by
    apply transfinite_induction
      (P := VBTripleLevel1 B j m c z (booleanOrder B m c z))
      (VBTripleLevel1.definable B j m c z (booleanOrder B m c z))
    intro μ₁ ih₁
    have hStep2 : ∀ μ₂ : Ordinal V,
        VBTripleLevel2 B j m c z (booleanOrder B m c z) μ₁.val μ₂.val := by
      apply transfinite_induction
        (P := VBTripleLevel2 B j m c z (booleanOrder B m c z) μ₁.val)
        (VBTripleLevel2.definable_pred B j m c z (booleanOrder B m c z) μ₁.val)
      intro μ₂ ih₂
      have hStep3 : ∀ μ₃ : Ordinal V,
          VBTripleLevel3 B j m c z (booleanOrder B m c z) μ₁.val μ₂.val μ₃.val := by
        apply transfinite_induction
          (P := VBTripleLevel3 B j m c z (booleanOrder B m c z) μ₁.val μ₂.val)
          (VBTripleLevel3.definable_pred B j m c z (booleanOrder B m c z) μ₁.val μ₂.val)
        intro μ₃ ih₃ x y w hMax hMid hMin hx hy hw
        -- Unified induction hypothesis for any triple strictly smaller in `OrdinalLex3`.
        have hIH : ∀ x' y' w' : V,
            OrdinalLex3
              (ordinalTripleMax (vbRank B x') (vbRank B y') (vbRank B w'))
              (ordinalTripleMid (vbRank B x') (vbRank B y') (vbRank B w'))
              (ordinalTripleMin (vbRank B x') (vbRank B y') (vbRank B w'))
              (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) →
            VBTripleProp B j m c z (booleanOrder B m c z) x' y' w' := by
          intro x' y' w' hLex
          rw [hMax, hMid, hMin] at hLex
          have h1Ord := ordinalTripleMax_isOrdinal (vbRank_isOrdinal B x')
            (vbRank_isOrdinal B y') (vbRank_isOrdinal B w')
          have h2Ord := ordinalTripleMid_isOrdinal (vbRank_isOrdinal B x')
            (vbRank_isOrdinal B y') (vbRank_isOrdinal B w')
          have h3Ord := ordinalTripleMin_isOrdinal (vbRank_isOrdinal B x')
            (vbRank_isOrdinal B y') (vbRank_isOrdinal B w')
          rcases hLex with h1lt | ⟨h1eq, h2lt | ⟨h2eq, h3lt⟩⟩
          · exact ih₁ (IsOrdinal.toOrdinal (ordinalTripleMax (vbRank B x') (vbRank B y') (vbRank B w')))
              (Ordinal.lt_def.mpr (by simpa using h1lt))
              _ h2Ord _ h3Ord x' y' w' rfl rfl rfl
          · exact ih₂ (IsOrdinal.toOrdinal (ordinalTripleMid (vbRank B x') (vbRank B y') (vbRank B w')))
              (Ordinal.lt_def.mpr (by simpa using h2lt))
              _ h3Ord x' y' w' h1eq rfl rfl
          · exact ih₃ (IsOrdinal.toOrdinal (ordinalTripleMin (vbRank B x') (vbRank B y') (vbRank B w')))
              (Ordinal.lt_def.mpr (by simpa using h3lt))
              x' y' w' h1eq h2eq rfl
        have hExy := vbEqVal_mem hComp hx hy
        have hEyw := vbEqVal_mem hComp hy hw
        have hExw := vbEqVal_mem hComp hx hw
        have hMxy := vbMemVal_mem hComp hx hy
        have hMyx := vbMemVal_mem hComp hy hx
        have hMwy := vbMemVal_mem hComp hw hy
        have hMyw := vbMemVal_mem hComp hy hw
        refine ⟨?_, ?_, ?_⟩
        · -- (1) Transitivity `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖` via (3) and IH.
          rw [vbEqVal_eq_meet_sub hComp hx hw]
          apply hB.le_meet (vbSubVal_mem hComp hx hw) (vbSubVal_mem hComp hw hx)
            (hB.meet_mem hExy hEyw)
          · -- First half: `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x ⊆ w‖`
            apply le_vbSubVal_of_meet_val_le hComp hx hw (hB.meet_mem hExy hEyw)
            intro t ht
            have htV := inBooleanUniverse_of_mem_domain hx ht
            have hxtB := vbVal_mem_carrier hx ht
            have hMty := vbMemVal_mem hComp htV hy
            have hMtw := vbMemVal_mem hComp htV hw
            have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, x ‘ t⟩ₖ,
                m ‘ ⟨vbMemVal B j m c z t y, vbEqVal B j m c z y w⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
              have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, x ‘ t⟩ₖ =
                  m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, x ‘ t⟩ₖ, vbEqVal B j m c z y w⟩ₖ := by
                rw [hB.meet_assoc hExy hEyw hxtB, hB.meet_comm hEyw hxtB,
                  ← hB.meet_assoc hExy hxtB hEyw]
              rw [hRearr]
              exact hB.meet_mono (hB.meet_mem hExy hxtB) hMty hEyw hEyw
                (meet_vbEqVal_val_le_vbMemVal_left hComp hx hy ht) (hB.order_refl hEyw)
            have hCall : OrdinalLex3
                (ordinalTripleMax (vbRank B y) (vbRank B t) (vbRank B w))
                (ordinalTripleMid (vbRank B y) (vbRank B t) (vbRank B w))
                (ordinalTripleMin (vbRank B y) (vbRank B t) (vbRank B w))
                (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
              obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 (vbRank B y) (vbRank B t) (vbRank B w)
              rw [s1, s2, s3]
              exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
                (vbRank_isOrdinal B w) (vbRank_lt_of_mem_domain hx ht)
            have hStep2 := (hIH y t w hCall hy htV hw).2.2
            exact hB.order_trans (hB.meet_mem (hB.meet_mem hExy hEyw) hxtB)
              (hB.meet_mem hMty hEyw) hMtw hStep1 hStep2
          · -- Second half: `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖w ⊆ x‖`
            apply le_vbSubVal_of_meet_val_le hComp hw hx (hB.meet_mem hExy hEyw)
            intro s hs
            have hsV := inBooleanUniverse_of_mem_domain hw hs
            have hwsB := vbVal_mem_carrier hw hs
            have hMsy := vbMemVal_mem hComp hsV hy
            have hMsx := vbMemVal_mem hComp hsV hx
            have hEyx := vbEqVal_mem hComp hy hx
            have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, w ‘ s⟩ₖ,
                m ‘ ⟨vbMemVal B j m c z s y, vbEqVal B j m c z y x⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
              have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, w ‘ s⟩ₖ =
                  m ‘ ⟨m ‘ ⟨vbEqVal B j m c z y w, w ‘ s⟩ₖ, vbEqVal B j m c z y x⟩ₖ := by
                rw [hB.meet_assoc hExy hEyw hwsB, hB.meet_comm hExy (hB.meet_mem hEyw hwsB),
                  vbEqVal_symm hComp hx hy]
              rw [hRearr]
              exact hB.meet_mono (hB.meet_mem hEyw hwsB) hMsy hEyx hEyx
                (meet_vbEqVal_val_le_vbMemVal_right hComp hy hw hs) (hB.order_refl hEyx)
            have hCall : OrdinalLex3
                (ordinalTripleMax (vbRank B y) (vbRank B s) (vbRank B x))
                (ordinalTripleMid (vbRank B y) (vbRank B s) (vbRank B x))
                (ordinalTripleMin (vbRank B y) (vbRank B s) (vbRank B x))
                (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
              -- Permute `(y, s, x) ↦ (s, y, x)` and `(x, y, w) ↦ (w, y, x)`.
              obtain ⟨a1, a2, a3⟩ := ordinalTripleSorted_swap12 (vbRank B y) (vbRank B s) (vbRank B x)
              obtain ⟨b1, b2, b3⟩ := ordinalTripleSorted_swap23 (vbRank B x) (vbRank B y) (vbRank B w)
              obtain ⟨c1, c2, c3⟩ := ordinalTripleSorted_swap12 (vbRank B x) (vbRank B w) (vbRank B y)
              obtain ⟨d1, d2, d3⟩ := ordinalTripleSorted_swap23 (vbRank B w) (vbRank B x) (vbRank B y)
              rw [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
              exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B w) (vbRank_isOrdinal B y)
                (vbRank_isOrdinal B x) (vbRank_lt_of_mem_domain hw hs)
            have hStep2 := (hIH y s x hCall hy hsV hx).2.2
            exact hB.order_trans (hB.meet_mem (hB.meet_mem hExy hEyw) hwsB)
              (hB.meet_mem hMsy hEyx) hMsx hStep1 hStep2
        · -- (2) Left congruence `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖` via (1), IH, and LUB.
          apply meet_vbMemVal_le_of_domain hComp hx hy hExw hMwy
          intro t ht
          have htV := inBooleanUniverse_of_mem_domain hy ht
          have hExt := vbEqVal_mem hComp hx htV
          have hEwx := vbEqVal_mem hComp hw hx
          have hEwt := vbEqVal_mem hComp hw htV
          have hytB := vbVal_mem_carrier hy ht
          have hCall : OrdinalLex3
              (ordinalTripleMax (vbRank B w) (vbRank B x) (vbRank B t))
              (ordinalTripleMid (vbRank B w) (vbRank B x) (vbRank B t))
              (ordinalTripleMin (vbRank B w) (vbRank B x) (vbRank B t))
              (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
            -- Permute `(w, x, t) ↦ (t, x, w)` and `(x, y, w) ↦ (y, x, w)`.
            obtain ⟨a1, a2, a3⟩ := ordinalTripleSorted_swap23 (vbRank B w) (vbRank B x) (vbRank B t)
            obtain ⟨b1, b2, b3⟩ := ordinalTripleSorted_swap12 (vbRank B w) (vbRank B t) (vbRank B x)
            obtain ⟨c1, c2, c3⟩ := ordinalTripleSorted_swap23 (vbRank B t) (vbRank B w) (vbRank B x)
            obtain ⟨d1, d2, d3⟩ := ordinalTripleSorted_swap12 (vbRank B x) (vbRank B y) (vbRank B w)
            rw [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
            exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B y) (vbRank_isOrdinal B x)
              (vbRank_isOrdinal B w) (vbRank_lt_of_mem_domain hy ht)
          have hTrans := (hIH w x t hCall hw hx htV).1
          have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ, vbEqVal B j m c z x w⟩ₖ =
              m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w x, vbEqVal B j m c z x t⟩ₖ, y ‘ t⟩ₖ := by
            rw [vbEqVal_symm hComp hx hw,
              hB.meet_assoc hExt hytB hEwx, hB.meet_comm hytB hEwx,
              ← hB.meet_assoc hExt hEwx hytB, hB.meet_comm hExt hEwx]
          rw [hRearr]
          have hStep1 := hB.meet_mono (hB.meet_mem hEwx hExt) hEwt hytB hytB
            hTrans (hB.order_refl hytB)
          exact hB.order_trans (hB.meet_mem (hB.meet_mem hEwx hExt) hytB)
            (hB.meet_mem hEwt hytB) hMwy hStep1 (meet_eq_val_le_vbMemVal hComp hw hy ht)
        · -- (3) Right congruence `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖` via (2), IH, and LUB.
          apply meet_vbMemVal_le_of_domain hComp hy hx hExw hMyw
          intro t ht
          have htV := inBooleanUniverse_of_mem_domain hx ht
          have hEyt := vbEqVal_mem hComp hy htV
          have hEty := vbEqVal_mem hComp htV hy
          have hxtB := vbVal_mem_carrier hx ht
          have hMtw := vbMemVal_mem hComp htV hw
          have hCall : OrdinalLex3
              (ordinalTripleMax (vbRank B t) (vbRank B w) (vbRank B y))
              (ordinalTripleMid (vbRank B t) (vbRank B w) (vbRank B y))
              (ordinalTripleMin (vbRank B t) (vbRank B w) (vbRank B y))
              (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
            obtain ⟨a1, a2, a3⟩ := ordinalTripleSorted_swap23 (vbRank B t) (vbRank B w) (vbRank B y)
            rw [a1, a2, a3]
            exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
              (vbRank_isOrdinal B w) (vbRank_lt_of_mem_domain hx ht)
          have hLeftCongr := (hIH t w y hCall htV hw hy).2.1
          have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z y t, x ‘ t⟩ₖ, vbEqVal B j m c z x w⟩ₖ =
              m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x w, x ‘ t⟩ₖ, vbEqVal B j m c z t y⟩ₖ := by
            rw [vbEqVal_symm hComp hy htV, hB.meet_assoc hEty hxtB hExw,
              hB.meet_comm hxtB hExw, hB.meet_comm hEty (hB.meet_mem hExw hxtB)]
          rw [hRearr]
          have hStep1 := hB.meet_mono (hB.meet_mem hExw hxtB) hMtw hEty hEty
            (meet_vbEqVal_val_le_vbMemVal_left hComp hx hw ht) (hB.order_refl hEty)
          exact hB.order_trans (hB.meet_mem (hB.meet_mem hExw hxtB) hEty)
            (hB.meet_mem hMtw hEty) hMyw hStep1 hLeftCongr
      intro μ₃ hμ₃
      exact hStep3 (IsOrdinal.toOrdinal μ₃)
    intro μ₂ hμ₂
    exact hStep2 (IsOrdinal.toOrdinal μ₂)
  intro x y w hx hy hw
  have h1 := ordinalTripleMax_isOrdinal (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    (vbRank_isOrdinal B w)
  have h2 := ordinalTripleMid_isOrdinal (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    (vbRank_isOrdinal B w)
  have h3 := ordinalTripleMin_isOrdinal (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    (vbRank_isOrdinal B w)
  exact hMain (IsOrdinal.toOrdinal (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w)))
    _ h2 _ h3 x y w rfl rfl rfl hx hy hw

/-- Transitivity of Boolean equality on `V^B`: `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖`. -/
theorem vbEqVal_trans {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ,
      vbEqVal B j m c z x w⟩ₖ ∈ booleanOrder B m c z :=
  (vb_triple_inequalities hComp x y w hx hy hw).1

/-- Left congruence of Boolean membership on `V^B`: `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖`. -/
theorem vbMemVal_congr_left {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x w⟩ₖ,
      vbMemVal B j m c z w y⟩ₖ ∈ booleanOrder B m c z :=
  (vb_triple_inequalities hComp x y w hx hy hw).2.1

/-- Right congruence of Boolean membership on `V^B`: `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖`. -/
theorem vbMemVal_congr_right {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    ⟨m ‘ ⟨vbMemVal B j m c z y x, vbEqVal B j m c z x w⟩ₖ,
      vbMemVal B j m c z y w⟩ₖ ∈ booleanOrder B m c z :=
  (vb_triple_inequalities hComp x y w hx hy hw).2.2

/-- Full 4-variable congruence of Boolean membership on `V^B`:
`‖x ∈ y‖ ∧ ‖x' = x‖ ∧ ‖y' = y‖ ≤_B ‖x' ∈ y'‖`. -/
theorem vbMemVal_congr {B j m c z o x y x' y' : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (hx' : InBooleanUniverse B x') (hy' : InBooleanUniverse B y') :
    ⟨m ‘ ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x' x⟩ₖ, vbEqVal B j m c z y' y⟩ₖ,
      vbMemVal B j m c z x' y'⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hMxy := vbMemVal_mem hComp hx hy
  have hMx'y := vbMemVal_mem hComp hx' hy
  have hMx'y' := vbMemVal_mem hComp hx' hy'
  have hExx' := vbEqVal_mem hComp hx hx'
  have hEyy' := vbEqVal_mem hComp hy hy'
  rw [vbEqVal_symm hComp hx' hx, vbEqVal_symm hComp hy' hy]
  have hStep1 := hB.meet_mono (hB.meet_mem hMxy hExx') hMx'y hEyy' hEyy'
    (vbMemVal_congr_left hComp hx hy hx') (hB.order_refl hEyy')
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hMxy hExx') hEyy')
    (hB.meet_mem hMx'y hEyy') hMx'y' hStep1 (vbMemVal_congr_right hComp hy hx' hy')

/-! ### Part 4: Every Stage `V^B_α` Forms a Boolean-Valued Structure -/

/-- The internal equality-valuation function on `vbStage B α ×ˢ vbStage B α`. -/
noncomputable def vbStageEqFun (B j m c z α : V) : V :=
  letI := vbEqVal.definable B j m c z
  {w ∈ (vbStage B α ×ˢ vbStage B α) ×ˢ B ;
    kpair.π₂ w = vbEqVal B j m c z (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w))}

/-- The internal membership-valuation function on `vbStage B α ×ˢ vbStage B α`. -/
noncomputable def vbStageMemFun (B j m c z α : V) : V :=
  letI := vbMemVal.definable B j m c z
  {w ∈ (vbStage B α ×ˢ vbStage B α) ×ˢ B ;
    kpair.π₂ w = vbMemVal B j m c z (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w))}

theorem vbStageEqFun_mem_function {B j m c z o α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α) :
    vbStageEqFun B j m c z α ∈ B ^ (vbStage B α ×ˢ vbStage B α) := by
  apply mem_function.intro sep_subset
  intro pair hpair
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpair
  have hxV : InBooleanUniverse B x := ⟨α, hα, hx⟩
  have hyV : InBooleanUniverse B y := ⟨α, hα, hy⟩
  refine ExistsUnique.intro (vbEqVal B j m c z x y) ?_ ?_
  · exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, vbEqVal_mem hComp hxV hyV⟩, by simp⟩
  · intro b hb
    simpa only [vbStageEqFun, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb).2

theorem vbStageMemFun_mem_function {B j m c z o α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α) :
    vbStageMemFun B j m c z α ∈ B ^ (vbStage B α ×ˢ vbStage B α) := by
  apply mem_function.intro sep_subset
  intro pair hpair
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpair
  have hxV : InBooleanUniverse B x := ⟨α, hα, hx⟩
  have hyV : InBooleanUniverse B y := ⟨α, hα, hy⟩
  refine ExistsUnique.intro (vbMemVal B j m c z x y) ?_ ?_
  · exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, vbMemVal_mem hComp hxV hyV⟩, by simp⟩
  · intro b hb
    simpa only [vbStageMemFun, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hb).2

theorem vbStageEqFun_apply {B j m c z o α x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α)
    (hx : x ∈ vbStage B α) (hy : y ∈ vbStage B α) :
    (vbStageEqFun B j m c z α) ‘ ⟨x, y⟩ₖ = vbEqVal B j m c z x y :=
  value_eq_of_kpair_mem (vbStageEqFun_mem_function hComp hα)
    (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩,
      vbEqVal_mem hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩⟩, by simp⟩)

theorem vbStageMemFun_apply {B j m c z o α x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α)
    (hx : x ∈ vbStage B α) (hy : y ∈ vbStage B α) :
    (vbStageMemFun B j m c z α) ‘ ⟨x, y⟩ₖ = vbMemVal B j m c z x y :=
  value_eq_of_kpair_mem (vbStageMemFun_mem_function hComp hα)
    (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩,
      vbMemVal_mem hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩⟩, by simp⟩)

/-- Every stage `V^B_α`, equipped with the restricted internal functions `vbStageEqFun` and
`vbStageMemFun`, is a Boolean-valued structure (`IsBooleanValuedStructureOn`) over `B`. -/
theorem vbStage_isBooleanValuedStructureOn {B j m c z o α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α) :
    IsBooleanValuedStructureOn B j m c z o (vbStage B α)
      (vbStageEqFun B j m c z α) (vbStageMemFun B j m c z α) := by
  refine ⟨hComp, vbStageEqFun_mem_function hComp hα, vbStageMemFun_mem_function hComp hα,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [vbStageEqFun_apply hComp hα hx hx]
    exact vbEqVal_refl hComp ⟨α, hα, hx⟩
  · intro x hx y hy
    rw [vbStageEqFun_apply hComp hα hx hy, vbStageEqFun_apply hComp hα hy hx]
    exact vbEqVal_symm hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩
  · intro x hx y hy w hw
    rw [vbStageEqFun_apply hComp hα hx hy, vbStageEqFun_apply hComp hα hy hw,
      vbStageEqFun_apply hComp hα hx hw]
    exact vbEqVal_trans hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩ ⟨α, hα, hw⟩
  · intro x hx y hy x' hx' y' hy'
    rw [vbStageMemFun_apply hComp hα hx hy, vbStageEqFun_apply hComp hα hx' hx,
      vbStageEqFun_apply hComp hα hy' hy, vbStageMemFun_apply hComp hα hx' hy']
    exact vbMemVal_congr hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩ ⟨α, hα, hx'⟩ ⟨α, hα, hy'⟩

end LO.FirstOrder.SetTheory
