module

public import Foundation.FirstOrder.SetTheory.BooleanUniverseSemantics
public import Foundation.FirstOrder.SetTheory.BooleanDenseAntichain
public import Foundation.FirstOrder.SetTheory.BooleanDistributivityRefinement
public import Foundation.FirstOrder.SetTheory.BooleanOpenDense

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Extensionality, Mixing Lemma, and Fullness (Maximum Principle) of `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)`:
1. **Extensionality in `V^B` (pure `ZF`)**:
   - `vbExt_mem_imp_le_val_imp`: for `x, y ∈ V^B` and `t ∈ dom x`,
     `c(‖t ∈ x‖) ∨ ‖t ∈ y‖ ≤_B c(x(t)) ∨ ‖t ∈ y‖`.
   - `vbExt_all_iff_le_eqVal`: taking greatest lower bounds and meet `m` with `x` and `y` switched,
     `⟦∀ w, w ∈ x ↔ w ∈ y⟧ ≤_B ⟦x = y⟧`.
   - `vbExt_all_iff_eq_eqVal` and `vbModels_extentionality`: equality holds and `Axiom.extentionality`
     evaluates to `o` in `V^B`.
2. **The Mixing Lemma (pure `ZF`)**:
   - Given a pairwise-disjoint set `A ⊆ B` (`∀ a, a' ∈ A, a ≠ a' → m(a, a') = z`) and an internal
     function `f` with `domain f = A` and `∀ a ∈ A, f ‘ a ∈ V^B`, we form the domain union
     `vbMixDomain f = ⋃_{a ∈ A} dom(f ‘ a)` and define `u = vbMix B m c z f` on `vbMixDomain f` by
     `u(t) = ⋁_{a ∈ A} (a ∧ vbEvalZero z (f ‘ a) t)`.
   - By infinite distributivity of `m` over least upper bounds (`isBooleanFamilyJoin_meet_left`)
     and pairwise disjointness, `a ∧ u(t) = a ∧ vbEvalZero z (f ‘ a) t` (`vbMix_meet_apply_eq`),
     yielding `u ∈ V^B` (`vbMix_inBooleanUniverse`) and `∀ a ∈ A, a ≤_B ‖u = f ‘ a‖` (`vb_mixing`).
3. **Fullness / Maximum Principle of `V^B` (`ZF` + `HasChoice V`)**:
   - For any existential formula `∃⁰ φ` with `b₀ = ⟦∃⁰ φ⟧^{V^B}(e, ε) ≠ z`, the set `D` of nonzero
     `b ∈ B` admitting some `x ∈ V^B` with `b ≤_B ⟦φ(x, e)⟧^{V^B}` is open and dense in the
     principal interval Boolean algebra `B ↾ b₀` (`vbWitnessDenseSet_isOpenDense`).
   - Using `HasChoice V` (Zorn's Lemma via `exists_partition_subset_dense` on `B ↾ b₀` for a
     maximal antichain `A ⊆ D` with join `b₀`, plus Scott's trick and
     `HasChoice.exists_function_of_definableRelation` for a witness map `f : A → V^B`), the Mixing
     Lemma produces `u ∈ V^B` with `∀ a ∈ A, a ≤_B ‖u = f ‘ a‖`.
   - By Boolean substitutivity of equality (`vbFormulaVal_congr_head`), `⟦φ(u, e)⟧^{V^B}` is an
     upper bound of `A`, hence `b₀ ≤_B ⟦φ(u, e)⟧^{V^B}`, giving `⟦∃⁰ φ⟧ = ⟦φ(u)⟧` (`vb_fullness`)
     and its dual `⟦∀⁰ φ⟧ = ⟦φ(u)⟧` (`vb_fullness_all`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Helper: The Empty Function Belongs to `V^B` -/

theorem empty_inBooleanUniverse (B : V) : InBooleanUniverse B (∅ : V) := by
  refine ⟨succ (0 : V), IsOrdinal.succ (α := (0 : V)), ?_⟩
  rw [vbStage_succ B (inferInstance : IsOrdinal (0 : V))]
  refine (mem_vbSuccStep_iff_domain_range).mpr ⟨?_, ?_, ?_⟩
  · refine ⟨∅, B, mem_function.intro (empty_subset _) (fun x hx ↦ False.elim (not_mem_empty hx))⟩
  · intro t ht
    obtain ⟨v, hv⟩ := mem_domain_iff.mp ht
    exact False.elim (not_mem_empty hv)
  · intro y hy
    obtain ⟨t, ht⟩ := mem_range_iff.mp hy
    exact False.elim (not_mem_empty ht)

/-! ### Part 1: Extensionality in `V^B` (Pure ZF) -/

/-- The formula `∀ z, z ∈ x ↔ z ∈ y` with two free variables `x, y`. -/
def vbExtEquivFormula : Semisentence ℒₛₑₜ 2 := “x y. ∀ z, z ∈ x ↔ z ∈ y”

/-- The formula `x = y` with two free variables `x, y`. -/
def vbExtEqFormula : Semisentence ℒₛₑₜ 2 := “x y. x = y”

/-- Pointwise comparison for `t ∈ dom x`:
`c(‖t ∈ x‖) ∨ ‖t ∈ y‖ ≤_B c(x(t)) ∨ ‖t ∈ y‖`. -/
theorem vbExt_mem_imp_le_val_imp {B j m c z o x y t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ht : t ∈ domain x) :
    ⟨j ‘ ⟨c ‘ (vbMemVal B j m c z t x), vbMemVal B j m c z t y⟩ₖ,
     j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have htV := inBooleanUniverse_of_mem_domain hx ht
  have hxtB := vbVal_mem_carrier hx ht
  have hMtx := vbMemVal_mem hComp htV hx
  have hMty := vbMemVal_mem hComp htV hy
  have hComplLe : ⟨c ‘ (vbMemVal B j m c z t x), c ‘ (x ‘ t)⟩ₖ ∈ booleanOrder B m c z :=
    (hB.compl_le_compl_iff hxtB hMtx).mpr (vbMemVal_ge_val hComp hx ht)
  exact hB.join_mono (hB.compl_mem hMtx) (hB.compl_mem hxtB) hMty hMty hComplLe (hB.order_refl hMty)

/-- Any lower bound `d ∈ B` of `{c(‖w ∈ x‖) ∨ ‖w ∈ y‖ | w ∈ V^B}` lies below `‖x ⊆ y‖`. -/
theorem vbExt_lowerBound_le_subVal {B j m c z o x y d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hd : d ∈ B)
    (hLow : ∀ w, InBooleanUniverse B w →
      ⟨d, j ‘ ⟨c ‘ (vbMemVal B j m c z w x), vbMemVal B j m c z w y⟩ₖ⟩ₖ ∈
        booleanOrder B m c z) :
    ⟨d, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  apply (vbSubVal_isFamilyMeet hComp hx hy).2.2 d hd
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hx ht
  have hxtB := vbVal_mem_carrier hx ht
  have hMtx := vbMemVal_mem hComp htV hx
  have hMty := vbMemVal_mem hComp htV hy
  dsimp only
  exact hB.order_trans hd (hB.join_mem (hB.compl_mem hMtx) hMty)
    (hB.join_mem (hB.compl_mem hxtB) hMty)
    (hLow t htV) (vbExt_mem_imp_le_val_imp hComp hx hy ht)

/-- **Extensionality inequality in `V^B`**:
`⟦∀ z, z ∈ x ↔ z ∈ y⟧^{V^B} ≤_B ⟦x = y⟧^{V^B}`. -/
theorem vbExt_all_iff_le_eqVal {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    ⟨vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula,
     vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEqFormula⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have heVB : ∀ i : Fin 2, InBooleanUniverse B ((![x, y] : Fin 2 → V) i) := by
    intro i; fin_cases i <;> assumption
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  set E := vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula
  have hEB : E ∈ B := vbFormulaVal_mem hComp heVB hεVB vbExtEquivFormula
  have hBody (w : V) (hw : InBooleanUniverse B w) :
      ⟨E, m ‘ ⟨j ‘ ⟨c ‘ (vbMemVal B j m c z w x), vbMemVal B j m c z w y⟩ₖ,
               j ‘ ⟨c ‘ (vbMemVal B j m c z w y), vbMemVal B j m c z w x⟩ₖ⟩ₖ⟩ₖ ∈
        booleanOrder B m c z := by
    have hInst := vbFormulaVal_all_le_inst hComp heVB hεVB
      (“#0 ∈ #1 ↔ #0 ∈ #2” : Semisentence ℒₛₑₜ 3) hw
    have hwVB : ∀ i : Fin 3, InBooleanUniverse B ((w :> ![x, y]) i) := fun i ↦ Fin.cases hw heVB i
    rw [vbFormulaVal_iff hComp hwVB hεVB “#0 ∈ #1” “#0 ∈ #2”] at hInst
    exact hInst
  have hLeXY : ⟨E, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
    apply vbExt_lowerBound_le_subVal hComp hx hy hEB
    intro w hw
    have hMwx := vbMemVal_mem hComp hw hx
    have hMwy := vbMemVal_mem hComp hw hy
    have hL := hB.join_mem (hB.compl_mem hMwx) hMwy
    have hR := hB.join_mem (hB.compl_mem hMwy) hMwx
    exact hB.order_trans hEB (hB.meet_mem hL hR) hL (hBody w hw) (hB.meet_le_left hL hR)
  have hLeYX : ⟨E, vbSubVal B j m c z y x⟩ₖ ∈ booleanOrder B m c z := by
    apply vbExt_lowerBound_le_subVal hComp hy hx hEB
    intro w hw
    have hMwx := vbMemVal_mem hComp hw hx
    have hMwy := vbMemVal_mem hComp hw hy
    have hL := hB.join_mem (hB.compl_mem hMwx) hMwy
    have hR := hB.join_mem (hB.compl_mem hMwy) hMwx
    exact hB.order_trans hEB (hB.meet_mem hL hR) hR (hBody w hw) (hB.meet_le_right hL hR)
  change ⟨E, vbEqVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z
  rw [vbEqVal_eq_meet_sub hComp hx hy]
  exact hB.le_meet (vbSubVal_mem hComp hx hy) (vbSubVal_mem hComp hy hx) hEB hLeXY hLeYX

/-- Converse inequality: `⟦x = y⟧^{V^B} ≤_B ⟦∀ z, z ∈ x ↔ z ∈ y⟧^{V^B}`. -/
theorem vbEqVal_le_ext_all_iff {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    ⟨vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEqFormula,
     vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have heVB : ∀ i : Fin 2, InBooleanUniverse B ((![x, y] : Fin 2 → V) i) := by
    intro i; fin_cases i <;> assumption
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hMeet := vbFormulaVal_all_isClassMeet hComp heVB hεVB
    (“#0 ∈ #1 ↔ #0 ∈ #2” : Semisentence ℒₛₑₜ 3)
  have hExy := vbEqVal_mem hComp hx hy
  apply hMeet.2.2 (vbEqVal B j m c z x y) hExy
  intro w hw
  have hwVB : ∀ i : Fin 3, InBooleanUniverse B ((w :> ![x, y]) i) := fun i ↦ Fin.cases hw heVB i
  dsimp only
  rw [vbFormulaVal_iff hComp hwVB hεVB “#0 ∈ #1” “#0 ∈ #2”]
  have hMwx := vbMemVal_mem hComp hw hx
  have hMwy := vbMemVal_mem hComp hw hy
  have hL : ⟨vbEqVal B j m c z x y,
      j ‘ ⟨c ‘ (vbMemVal B j m c z w x), vbMemVal B j m c z w y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    apply (hB.meet_le_iff_le_compl_join_right hExy hMwx hMwy).mp
    rw [hB.meet_comm hExy hMwx]
    exact vbMemVal_congr_right hComp hx hw hy
  have hR : ⟨vbEqVal B j m c z x y,
      j ‘ ⟨c ‘ (vbMemVal B j m c z w y), vbMemVal B j m c z w x⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    apply (hB.meet_le_iff_le_compl_join_right hExy hMwy hMwx).mp
    rw [hB.meet_comm hExy hMwy, vbEqVal_symm hComp hx hy]
    exact vbMemVal_congr_right hComp hy hw hx
  exact hB.le_meet (hB.join_mem (hB.compl_mem hMwx) hMwy) (hB.join_mem (hB.compl_mem hMwy) hMwx)
    hExy hL hR

/-- Exact equality: `⟦∀ z, z ∈ x ↔ z ∈ y⟧^{V^B} = ⟦x = y⟧^{V^B}`. -/
theorem vbExt_all_iff_eq_eqVal {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula =
      vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEqFormula := by
  have heVB : ∀ i : Fin 2, InBooleanUniverse B ((![x, y] : Fin 2 → V) i) := by
    intro i; fin_cases i <;> assumption
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  exact hComp.1.order_antisymm
    (vbFormulaVal_mem hComp heVB hεVB vbExtEquivFormula)
    (vbFormulaVal_mem hComp heVB hεVB vbExtEqFormula)
    (vbExt_all_iff_le_eqVal hComp hx hy)
    (vbEqVal_le_ext_all_iff hComp hx hy)

/-- The Axiom of Extensionality (`Axiom.extentionality`) holds with value `o` in `V^B`. -/
theorem vbModels_extentionality {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o Axiom.extentionality := by
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  unfold VBModelsSentence vbFormulaValSentence Axiom.extentionality
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) hεVB]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦
    Fin.cases hx (fun j ↦ Fin.elim0 j) i
  rw [vbFormulaVal_all_eq_one_iff hComp hx1 hεVB]
  intro y hy
  have hxy : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> (![] : Fin 0 → V)) i) := fun i ↦
    Fin.cases hy hx1 i
  rw [vbFormulaVal_iff_eq_one_iff hComp hxy hεVB]
  have hSwap : (y :> x :> (![] : Fin 0 → V)) = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [hSwap]
  -- In `Axiom.extentionality` (`∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y`), `#1` is `x` and `#0` is `y`.
  have hSymmL : vbFormulaVal B j m c z o ![y, x] Empty.elim “#1 = #0” =
      vbEqVal B j m c z x y := rfl
  have hSymmR : vbFormulaVal B j m c z o ![y, x] Empty.elim “∀ z, z ∈ #2 ↔ z ∈ #1” =
      vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula := by
    simp only [vbFormulaVal_all, vbExtEquivFormula]
    congr 1
  change vbFormulaVal B j m c z o ![y, x] Empty.elim “#1 = #0” =
    vbFormulaVal B j m c z o ![y, x] Empty.elim “∀ z, z ∈ #2 ↔ z ∈ #1”
  rw [hSymmL, hSymmR, vbExt_all_iff_eq_eqVal hComp hx hy]
  rfl

/-! ### Part 2: The Mixing Lemma (Pure ZF) -/

/-- Zero-extended evaluation of `x ∈ V^B`: returns `x ‘ t` if `t ∈ domain x`, and `z` otherwise. -/
noncomputable def vbEvalZero (z x t : V) : V := by
  classical
  exact if t ∈ domain x then x ‘ t else z

omit [V ⊧ₘ* 𝗭𝗙] in
instance vbEvalZero.definable : ℒₛₑₜ-function₃[V] vbEvalZero := by
  have hd : ℒₛₑₜ-relation₄[V] (fun y z x t : V ↦
      (t ∈ domain x ∧ y = x ‘ t) ∨ (t ∉ domain x ∧ y = z)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = vbEvalZero (v 1) (v 2) (v 3) ↔ _
  by_cases h : v 3 ∈ domain (v 2)
  · simp [vbEvalZero, h]
  · simp [vbEvalZero, h]

theorem vbEvalZero_mem {B j m c z o x : V} (t : V)
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbEvalZero z x t ∈ B := by
  by_cases ht : t ∈ domain x
  · simp only [vbEvalZero, if_pos ht]
    exact vbVal_mem_carrier hx ht
  · simp only [vbEvalZero, if_neg ht]
    exact hB.zero_mem

/-- The union of the domains of all values `f ‘ a` (`a ∈ domain f`). -/
noncomputable def vbMixDomain (f : V) : V :=
  {t ∈ ⋃ˢ (⋃ˢ (⋃ˢ (range f))) ; ∃ a ∈ domain f, t ∈ domain (f ‘ a)}

omit [V ⊧ₘ* 𝗭𝗙] in
theorem mem_vbMixDomain_iff {f t : V} (hf : IsFunction f) :
    t ∈ vbMixDomain f ↔ ∃ a ∈ domain f, t ∈ domain (f ‘ a) := by
  simp only [vbMixDomain, mem_sep_iff]
  refine ⟨And.right, fun ⟨a, ha, ht⟩ ↦ ⟨?_, a, ha, ht⟩⟩
  have hfaRan : f ‘ a ∈ range f := value_mem_range (IsFunction.mem_function f) ha
  obtain ⟨v, hv⟩ := mem_domain_iff.mp ht
  have hPair : ⟨t, v⟩ₖ ∈ ⋃ˢ (range f) := mem_sUnion_iff.mpr ⟨f ‘ a, hfaRan, hv⟩
  have hSing : ({t} : V) ∈ ⋃ˢ (⋃ˢ (range f)) :=
    mem_sUnion_iff.mpr ⟨⟨t, v⟩ₖ, hPair, by simp [kpair]⟩
  exact mem_sUnion_iff.mpr ⟨{t}, hSing, by simp⟩

/-- The set of meet terms `{ a ∧ vbEvalZero z (f ‘ a) t | a ∈ domain f } ⊆ B`. -/
noncomputable def vbMixTerms (B m z f t : V) : V :=
  {b ∈ B ; ∃ a ∈ domain f, b = m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ}

omit [V ⊧ₘ* 𝗭𝗙] in
instance vbMixTerms.definable : Language.DefinableFunction₅ ℒₛₑₜ (vbMixTerms (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun S B m z f t : V ↦
      ∀ b, b ∈ S ↔ b ∈ B ∧ ∃ a ∈ domain f, b = m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbMixTerms (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, vbMixTerms, mem_sep_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem vbMix_graph_definable (B m c z f : V) :
    ℒₛₑₜ-predicate[V] (fun w : V ↦
      IsBooleanJoin B m c z (vbMixTerms B m z f (kpair.π₁ w)) (kpair.π₂ w)) := by
  let g : Fin 6 → (Fin 1 → V) → V :=
    ![fun _ ↦ B, fun _ ↦ m, fun _ ↦ c, fun _ ↦ z,
      fun v ↦ vbMixTerms B m z f (kpair.π₁ (v 0)),
      fun v ↦ kpair.π₂ (v 0)]
  have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
    intro i
    fin_cases i
    · exact Language.DefinableFunction.const B
    · exact Language.DefinableFunction.const m
    · exact Language.DefinableFunction.const c
    · exact Language.DefinableFunction.const z
    · exact Language.DefinableFunction₅.comp (F := vbMixTerms)
        (Language.DefinableFunction.const B) (Language.DefinableFunction.const m)
        (Language.DefinableFunction.const z) (Language.DefinableFunction.const f)
        (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
    · exact Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0)
  have hs := Language.Definable.substitution (IsBooleanJoin.definable (V := V)) hg
  apply hs.of_iff
  intro v
  rfl

/-- The mixed element `u ∈ V^B` associated to a family `f : A → V^B` indexed by pairwise disjoint
elements `A ⊆ B`: `dom u = ⋃_{a ∈ A} dom(f ‘ a)` and
`u(t) = ⋁_{a ∈ A} (a ∧ vbEvalZero z (f ‘ a) t)`. -/
noncomputable def vbMix (B m c z f : V) : V :=
  sep (vbMixDomain f ×ˢ B)
    (fun w ↦ IsBooleanJoin B m c z (vbMixTerms B m z f (kpair.π₁ w)) (kpair.π₂ w))
    (vbMix_graph_definable B m c z f)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem vbMix_mem_function {B j m c z o f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    vbMix B m c z f ∈ B ^ (vbMixDomain f) := by
  have hB := hComp.1
  apply mem_function.intro sep_subset
  intro t ht
  obtain ⟨b, hb⟩ := (hComp.2 (vbMixTerms B m z f t) sep_subset).1
  refine ExistsUnique.intro b ?_ ?_
  · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨ht, hb.1.1⟩, by simpa using hb⟩
  · intro b' hb'
    have hb'Join : IsBooleanJoin B m c z (vbMixTerms B m z f t) b' := by
      simpa only [vbMix, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb').2
    exact hB.booleanJoin_unique hb'Join hb

omit [V ⊧ₘ* 𝗭𝗙] in
theorem vbMix_domain {B j m c z o f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    domain (vbMix B m c z f) = vbMixDomain f :=
  domain_eq_of_mem_function (vbMix_mem_function hComp)

theorem vbMix_apply_isFamilyJoin {B j m c z o A f t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAB : A ⊆ B) (hfDom : domain f = A)
    (hfVB : ∀ a ∈ A, InBooleanUniverse B (f ‘ a)) (ht : t ∈ vbMixDomain f) :
    IsBooleanFamilyJoin B m c z A (fun a ↦ m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ)
      ((vbMix B m c z f) ‘ t) := by
  have hB := hComp.1
  have hFun := vbMix_mem_function hComp (f := f)
  obtain ⟨b₀, hb₀⟩ := (hComp.2 (vbMixTerms B m z f t) sep_subset).1
  have hb₀Mem : ⟨t, b₀⟩ₖ ∈ vbMix B m c z f :=
    mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨ht, hb₀.1.1⟩, by simpa using hb₀⟩
  have hValEq : (vbMix B m c z f) ‘ t = b₀ := value_eq_of_kpair_mem hFun hb₀Mem
  have hJoin : IsBooleanJoin B m c z (vbMixTerms B m z f t) ((vbMix B m c z f) ‘ t) := by
    rwa [hValEq]
  apply isBooleanFamilyJoin_of_isBooleanJoin (H := vbMixTerms B m z f t) _ hJoin
  intro b
  simp only [vbMixTerms, mem_sep_iff, hfDom]
  constructor
  · exact And.right
  · rintro ⟨a, ha, rfl⟩
    exact ⟨hB.meet_mem (hAB a ha) (vbEvalZero_mem t hB (hfVB a ha)), a, ha, rfl⟩

/-- The mixed function `vbMix B m c z f` belongs to `V^B`. -/
theorem vbMix_inBooleanUniverse {B j m c z o A f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hfFun : IsFunction f) (hfDom : domain f = A)
    (hfVB : ∀ a ∈ A, InBooleanUniverse B (f ‘ a)) :
    InBooleanUniverse B (vbMix B m c z f) := by
  letI := vbRank.definable B
  obtain ⟨R, hR⟩ := replacement_exists_on_of_definableFunction A (fun a ↦ vbRank B (f ‘ a))
    (by definability)
  have hRord : ∀ γ ∈ R, IsOrdinal γ := by
    intro γ hγ
    obtain ⟨a, _, rfl⟩ := (hR γ).mp hγ
    exact vbRank_isOrdinal B (f ‘ a)
  have hα : IsOrdinal (⋃ˢ R) := IsOrdinal.sUnion hRord
  have hDomSub : vbMixDomain f ⊆ vbStage B (⋃ˢ R) := by
    intro t ht
    obtain ⟨a, haDom, hta⟩ := (mem_vbMixDomain_iff hfFun).mp ht
    have haA : a ∈ A := hfDom ▸ haDom
    have hRankMem : vbRank B (f ‘ a) ∈ R := (hR _).mpr ⟨a, haA, rfl⟩
    have hRankSub : vbRank B (f ‘ a) ⊆ ⋃ˢ R := subset_sUnion_of_mem hRankMem
    have htStage := domain_subset_vbStage_vbRank (hfVB a haA) t hta
    exact vbStage_mono B (vbRank_isOrdinal B (f ‘ a)) hα hRankSub t htStage
  refine ⟨succ (⋃ˢ R), IsOrdinal.succ (α := ⋃ˢ R), ?_⟩
  rw [vbStage_succ B hα]
  exact mem_vbSuccStep_iff_exists_function.mpr ⟨vbMixDomain f, hDomSub, vbMix_mem_function hComp⟩

/-- By infinite distributivity of `m` over least upper bounds and pairwise disjointness,
`a ∧ (vbMix B m c z f) ‘ t = a ∧ vbEvalZero z (f ‘ a) t` for every `a ∈ A` and `t ∈ dom u`. -/
theorem vbMix_meet_apply_eq {B j m c z o A f a t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAB : A ⊆ B) (hDisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → m ‘ ⟨a₁, a₂⟩ₖ = z)
    (hfDom : domain f = A) (hfVB : ∀ a' ∈ A, InBooleanUniverse B (f ‘ a'))
    (ha : a ∈ A) (ht : t ∈ vbMixDomain f) :
    m ‘ ⟨a, (vbMix B m c z f) ‘ t⟩ₖ = m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ := by
  have hB := hComp.1
  have hJoin := vbMix_apply_isFamilyJoin hComp hAB hfDom hfVB ht
  have hDist := hB.isBooleanFamilyJoin_meet_left (hAB a ha)
    (fun a' ha' ↦ hB.meet_mem (hAB a' ha') (vbEvalZero_mem t hB (hfVB a' ha'))) hJoin
  have hTarget : IsBooleanFamilyJoin B m c z A
      (fun a' ↦ m ‘ ⟨a, m ‘ ⟨a', vbEvalZero z (f ‘ a') t⟩ₖ⟩ₖ)
      (m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ) := by
    have haB := hAB a ha
    have hvaB := vbEvalZero_mem t hB (hfVB a ha)
    refine ⟨hB.meet_mem haB hvaB, ?_, ?_⟩
    · intro a' ha'
      have ha'B := hAB a' ha'
      have hva'B := vbEvalZero_mem t hB (hfVB a' ha')
      dsimp only
      by_cases hEq : a = a'
      · subst hEq
        rw [← hB.meet_assoc haB haB hvaB, hB.meet_self haB]
        exact hB.order_refl (hB.meet_mem haB hvaB)
      · rw [← hB.meet_assoc haB ha'B hva'B, hDisj a ha a' ha' hEq,
          hB.meet_comm hB.zero_mem hva'B, hB.meet_zero hva'B]
        exact hB.zero_le (hB.meet_mem haB hvaB)
    · intro d hd hUb
      have hInst := hUb a ha
      dsimp only at hInst
      rw [← hB.meet_assoc haB haB hvaB, hB.meet_self haB] at hInst
      exact hInst
  exact hB.isBooleanFamilyJoin_unique hDist hTarget

/-- **The Mixing Lemma** (pure `ZF`): for any set `A ⊆ B` of pairwise-disjoint elements and any
function `f` with `domain f = A` mapping each `a ∈ A` into `V^B`, there exists `u ∈ V^B` such that
`a ≤_B ‖u = f ‘ a‖` for every `a ∈ A`. -/
theorem vb_mixing {B j m c z o A f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAB : A ⊆ B) (hDisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → m ‘ ⟨a₁, a₂⟩ₖ = z)
    (hfFun : IsFunction f) (hfDom : domain f = A)
    (hfVB : ∀ a ∈ A, InBooleanUniverse B (f ‘ a)) :
    ∃ u : V, InBooleanUniverse B u ∧
      ∀ a ∈ A, ⟨a, vbEqVal B j m c z u (f ‘ a)⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  let u := vbMix B m c z f
  have huV : InBooleanUniverse B u := vbMix_inBooleanUniverse hComp hfFun hfDom hfVB
  refine ⟨u, huV, fun a ha ↦ ?_⟩
  have haB := hAB a ha
  have hfaV := hfVB a ha
  rw [vbEqVal_eq_meet_sub hComp huV hfaV]
  apply hB.le_meet (vbSubVal_mem hComp huV hfaV) (vbSubVal_mem hComp hfaV huV) haB
  · -- First half: `a ≤_B ‖u ⊆ f ‘ a‖`
    apply le_vbSubVal_of_meet_val_le hComp huV hfaV haB
    intro t htDom
    have htMix : t ∈ vbMixDomain f := (vbMix_domain hComp) ▸ htDom
    have htV := inBooleanUniverse_of_mem_domain huV htDom
    have hMeetEq := vbMix_meet_apply_eq hComp hAB hDisj hfDom hfVB ha htMix
    change ⟨m ‘ ⟨a, u ‘ t⟩ₖ, vbMemVal B j m c z t (f ‘ a)⟩ₖ ∈ booleanOrder B m c z
    rw [hMeetEq]
    by_cases hta : t ∈ domain (f ‘ a)
    · simp only [vbEvalZero, if_pos hta]
      have hValB := vbVal_mem_carrier hfaV hta
      exact hB.order_trans (hB.meet_mem haB hValB) hValB (vbMemVal_mem hComp htV hfaV)
        (hB.meet_le_right haB hValB) (vbMemVal_ge_val hComp hfaV hta)
    · simp only [vbEvalZero, if_neg hta, hB.meet_zero haB]
      exact hB.zero_le (vbMemVal_mem hComp htV hfaV)
  · -- Second half: `a ≤_B ‖f ‘ a ⊆ u‖`
    apply le_vbSubVal_of_meet_val_le hComp hfaV huV haB
    intro t hta
    have htMix : t ∈ vbMixDomain f := (mem_vbMixDomain_iff hfFun).mpr ⟨a, hfDom.symm ▸ ha, hta⟩
    have htDomU : t ∈ domain u := (vbMix_domain hComp).symm ▸ htMix
    have htV := inBooleanUniverse_of_mem_domain hfaV hta
    have hMeetEq := vbMix_meet_apply_eq hComp hAB hDisj hfDom hfVB ha htMix
    simp only [vbEvalZero, if_pos hta] at hMeetEq
    have huValB := vbVal_mem_carrier huV htDomU
    rw [← hMeetEq]
    exact hB.order_trans (hB.meet_mem haB huValB) huValB (vbMemVal_mem hComp htV huV)
      (hB.meet_le_right haB huValB) (vbMemVal_ge_val hComp huV htDomU)

/-! ### Part 3: Principal Interval Partitions, Open-Dense Witness Sets, and Fullness of `V^B` -/

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A Boolean partition of `p` inside the principal interval algebra `B ↾ p` is a Boolean partition
of `p` in the ambient algebra `B` (pairwise disjoint in `B` with least upper bound `p` in `B`). -/
theorem IsBooleanAlgebraOn.interval_partition_isBooleanPartitionOf {B j m c z o p A : V}
    (h : IsBooleanAlgebraOn B j m c z o) (hp : p ∈ B) (hpz : p ≠ z)
    (hPart : let I := booleanInterval B m p
      IsBooleanPartitionOf A I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c p) z p) :
    IsBooleanPartitionOf A B m c z p := by
  let I := booleanInterval B m p
  have hI := h.interval_isBooleanAlgebra hp hpz
  have hSub : I ⊆ B := fun _ ha ↦ (mem_booleanInterval.mp ha).1
  have hmRes : m ↾ (I ×ˢ I) ∈ I ^ (I ×ˢ I) := hI.meet_function
  have hAI : A ⊆ I := hPart.1.1
  have hAB : A ⊆ B := subset_trans hAI hSub
  refine ⟨⟨hAB, hPart.1.2.1, ?_⟩, ⟨hp, ?_⟩, ?_⟩
  · intro a ha b hb hab
    have hVal := restrict_value_eq_on_domain h.meet_function hmRes
      (kpair_mem_iff.mpr ⟨hAI a ha, hAI b hb⟩)
    exact hVal.symm.trans (hPart.1.2.2 a ha b hb hab)
  · intro a ha
    exact ((h.mem_interval_iff_le hp).mp (hAI a ha)).2
  · intro d hd
    have hdpI : m ‘ ⟨d, p⟩ₖ ∈ I :=
      (h.mem_interval_iff_le hp).mpr ⟨h.meet_mem hd.1 hp, h.meet_le_right hd.1 hp⟩
    have hUbI : BooleanUpperBound I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c p) z A
        (m ‘ ⟨d, p⟩ₖ) := by
      refine ⟨hdpI, fun a ha ↦ ?_⟩
      exact (h.interval_order_iff hp hpz (hAI a ha) hdpI).mpr
        (h.le_meet hd.1 hp (hAB a ha) (hd.2 a ha) (((h.mem_interval_iff_le hp).mp (hAI a ha)).2))
    have hpLeI := hPart.2.2 (m ‘ ⟨d, p⟩ₖ) hUbI
    have hpLeB : ⟨p, m ‘ ⟨d, p⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      (h.interval_order_iff hp hpz (h.interval_top_mem hp) hdpI).mp hpLeI
    exact h.order_trans hp (h.meet_mem hd.1 hp) hd.1 hpLeB (h.meet_le_left hd.1 hp)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem vb_definable_witness_pred {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B z O : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-predicate[V] (fun b : V ↦
      b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧ ∃ y : V, R (y :> x :> e) ∧ ⟨b, y⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · show ℒₛₑₜ-predicate[V] (fun b : V ↦ b ≠ z)
    definability
  · apply Language.Definable.exs
    apply Language.Definable.and
    · exact (InBooleanUniverse.definable B).retraction (fun _ : Fin 1 ↦ (0 : Fin 2))
    · apply Language.Definable.exs
      apply Language.Definable.and
      · let g : Fin (n + 2) → (Fin 3 → V) → V :=
          (fun w ↦ w 0) :> (fun w ↦ w 1) :> fun i _ ↦ e i
        have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
          intro i
          cases i using Fin.cases with
          | zero => exact Language.DefinableFunction.projection (0 : Fin 3)
          | succ i =>
            cases i using Fin.cases with
            | zero => exact Language.DefinableFunction.projection (1 : Fin 3)
            | succ j => exact Language.DefinableFunction.const (e j)
        have hs := Language.Definable.substitution hR hg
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
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (2 : Fin 3))
            (Language.DefinableFunction.projection (0 : Fin 3)))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem vb_definable_stageWitness_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B O : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation[V] (fun a α : V ↦
      IsOrdinal α ∧ ∃ x ∈ vbStage B α, ∃ y : V, R (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact (IsOrdinal.definable (V := V)).retraction (fun _ : Fin 1 ↦ (1 : Fin 2))
  · apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction₁.comp (F := vbStage B)
          (Language.DefinableFunction.projection (2 : Fin 3)))
        (Language.DefinableFunction.projection (0 : Fin 3))
    · apply Language.Definable.exs
      apply Language.Definable.and
      · let g : Fin (n + 2) → (Fin 4 → V) → V :=
          (fun w ↦ w 0) :> (fun w ↦ w 1) :> fun i _ ↦ e i
        have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
          intro i
          cases i using Fin.cases with
          | zero => exact Language.DefinableFunction.projection (0 : Fin 4)
          | succ i =>
            cases i using Fin.cases with
            | zero => exact Language.DefinableFunction.projection (1 : Fin 4)
            | succ j => exact Language.DefinableFunction.const (e j)
        have hs := Language.Definable.substitution hR hg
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
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (2 : Fin 4))
            (Language.DefinableFunction.projection (0 : Fin 4)))

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem vb_definable_least_of_rel {P : V → V → Prop} (hP : ℒₛₑₜ-relation[V] P) :
    ℒₛₑₜ-relation[V] (fun a α : V ↦ P a α ∧ ∀ β ∈ α, ¬ P a β) := by
  letI := hP
  definability

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem vb_definable_rel_section {P : V → V → Prop} (hP : ℒₛₑₜ-relation[V] P) (a : V) :
    ℒₛₑₜ-predicate[V] (fun α : V ↦ P a α) := by
  letI := hP
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem vb_definable_witnessMap_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (O : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation[V] (fun a x : V ↦ ∃ y : V, R (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ O) := by
  apply Language.Definable.exs
  apply Language.Definable.and
  · let g : Fin (n + 2) → (Fin 3 → V) → V :=
      (fun w ↦ w 0) :> (fun w ↦ w 2) :> fun i _ ↦ e i
    have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (0 : Fin 3)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection (2 : Fin 3)
        | succ j => exact Language.DefinableFunction.const (e j)
    have hs := Language.Definable.substitution hR hg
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
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (1 : Fin 3))
        (Language.DefinableFunction.projection (0 : Fin 3)))

/-- For an existential formula `∃⁰ φ` with nonzero Boolean value `b₀ = ⟦∃⁰ φ⟧^{V^B}(e, ε) ≠ z`,
there exists an internal set `D ⊆ B ↾ b₀` consisting of all nonzero `b ∈ B` admitting a witness
`x ∈ V^B` with `b ≤_B ⟦φ(x, e)⟧^{V^B}`, and `D` is open and dense in the principal interval
Boolean algebra `B ↾ b₀` (pure `ZF`). -/
theorem vbWitnessDenseSet_exists_openDense {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hb₀z : vbFormulaVal B j m c z o e ε (∃⁰ φ) ≠ z) :
    let b₀ := vbFormulaVal B j m c z o e ε (∃⁰ φ)
    let I := booleanInterval B m b₀
    ∃ D : V,
      (∀ b, b ∈ D ↔ b ∈ B ∧ b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧
        ⟨b, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z) ∧
      IsOpenDenseBooleanSubset D I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c b₀) z := by
  have hB := hComp.1
  let b₀ := vbFormulaVal B j m c z o e ε (∃⁰ φ)
  let I := booleanInterval B m b₀
  have hb₀ : b₀ ∈ B := vbFormulaVal_mem hComp he hε (∃⁰ φ)
  have hJoin := vbFormulaVal_exs_isClassJoin hComp he hε φ
  obtain ⟨_, Rφ, hDefφ, hSpecφ⟩ := vbFormulaVal_mem_and_definable hComp ε hε φ
  let D : V := sep B
    (fun b ↦ b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧
      ∃ y : V, Rφ (y :> x :> e) ∧ ⟨b, y⟩ₖ ∈ booleanOrder B m c z)
    (vb_definable_witness_pred B z (booleanOrder B m c z) e hDefφ)
  have hD : ∀ b, b ∈ D ↔ b ∈ B ∧ b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧
      ⟨b, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z := by
    intro b
    simp only [D, mem_sep_iff]
    constructor
    · rintro ⟨hbB, hbz, x, hx, y, hRy, hby⟩
      rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRy] at hby
      exact ⟨hbB, hbz, x, hx, hby⟩
    · rintro ⟨hbB, hbz, x, hx, hbx⟩
      exact ⟨hbB, hbz, x, hx, _, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl, hbx⟩
  have hDI : D ⊆ I := by
    intro b hb
    obtain ⟨hbB, _, x, hx, hbx⟩ := (hD b).mp hb
    have hxb₀ := vbFormulaVal_inst_le_exs hComp he hε φ hx
    exact (hB.mem_interval_iff_le hb₀).mpr
      ⟨hbB, hB.order_trans hbB
        (vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ) hb₀ hbx hxb₀⟩
  have hzD : z ∉ D := fun hz ↦ ((hD z).mp hz).2.1 rfl
  refine ⟨D, hD, ⟨hDI, hzD, ?_⟩, ?_⟩
  · -- Density in `B ↾ b₀`:
    intro p hpI hpz
    obtain ⟨hpB, hpb₀⟩ := (hB.mem_interval_iff_le hb₀).mp hpI
    have hEx : ∃ x : V, InBooleanUniverse B x ∧
        m ‘ ⟨p, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ≠ z := by
      by_contra hAllZero
      push_neg at hAllZero
      have hb₀Le : ⟨b₀, c ‘ p⟩ₖ ∈ booleanOrder B m c z := by
        apply hJoin.2.2 (c ‘ p) (hB.compl_mem hpB)
        intro x hx
        have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ
        refine mem_booleanOrder.mpr ⟨hφxB, hB.compl_mem hpB, ?_⟩
        unfold booleanDifference
        rw [hB.compl_involutive hpB, hB.meet_comm hφxB hpB]
        exact hAllZero x hx
      have hpLeCp := hB.order_trans hpB hb₀ (hB.compl_mem hpB) hpb₀ hb₀Le
      have hpEqZ : p = z :=
        ((hB.order_iff_meet_eq hpB (hB.compl_mem hpB)).mp hpLeCp).symm.trans (hB.meet_compl hpB)
      exact hpz hpEqZ
    obtain ⟨x, hx, hqz⟩ := hEx
    have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ
    let q := m ‘ ⟨p, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ
    have hqB : q ∈ B := hB.meet_mem hpB hφxB
    have hqD : q ∈ D := (hD q).mpr ⟨hqB, hqz, x, hx, hB.meet_le_right hpB hφxB⟩
    have hqp : ⟨q, p⟩ₖ ∈ booleanOrder B m c z := hB.meet_le_left hpB hφxB
    exact ⟨q, hqD, (hB.interval_order_iff hb₀ hb₀z (hDI q hqD) hpI).mpr hqp⟩
  · -- Openness (downward closure among nonzero elements of `B ↾ b₀`):
    intro d hdD b hbI hbz hbdI
    have hbdB := (hB.interval_order_iff hb₀ hb₀z hbI (hDI d hdD)).mp hbdI
    obtain ⟨hdB, _, x, hx, hdx⟩ := (hD d).mp hdD
    have hbB := (mem_booleanInterval.mp hbI).1
    have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ
    exact (hD b).mpr ⟨hbB, hbz, x, hx, hB.order_trans hbB hdB hφxB hbdB hdx⟩

/-- Using `HasChoice V` (for both Zorn's Lemma on `B ↾ b₀` and choosing witnesses via Scott's
trick), for any existential formula with `b₀ = ⟦∃⁰ φ⟧^{V^B}(e, ε) ≠ z`, there exist a maximal
antichain `A` below `b₀` (with `IsBooleanPartitionOf A B m c z b₀`, so `⋁ A = b₀`) and an
internal function `f` with `domain f = A` mapping each `a ∈ A` to a witness `f ‘ a ∈ V^B`
satisfying `a ≤_B ⟦φ(f ‘ a, e)⟧^{V^B}`. -/
theorem vb_exists_maximalAntichain_witnessMap {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hb₀z : vbFormulaVal B j m c z o e ε (∃⁰ φ) ≠ z) :
    let b₀ := vbFormulaVal B j m c z o e ε (∃⁰ φ)
    ∃ A f : V,
      IsBooleanPartitionOf A B m c z b₀ ∧
      IsFunction f ∧ domain f = A ∧
      (∀ a ∈ A, InBooleanUniverse B (f ‘ a) ∧
        ⟨a, vbFormulaVal B j m c z o ((f ‘ a) :> e) ε φ⟩ₖ ∈ booleanOrder B m c z) := by
  have hB := hComp.1
  let b₀ := vbFormulaVal B j m c z o e ε (∃⁰ φ)
  have hb₀ : b₀ ∈ B := vbFormulaVal_mem hComp he hε (∃⁰ φ)
  obtain ⟨D, hD, hOpen⟩ := vbWitnessDenseSet_exists_openDense hComp he hε φ hb₀z
  have hI := hB.interval_isBooleanAlgebra hb₀ hb₀z
  obtain ⟨A, hPartI, hAD⟩ := hI.exists_partition_subset_dense hAC hOpen.1.1 hOpen.1.2.1 hOpen.1.2.2
  have hPart := hB.interval_partition_isBooleanPartitionOf hb₀ hb₀z hPartI
  obtain ⟨_, Rφ, hDefφ, hSpecφ⟩ := vbFormulaVal_mem_and_definable hComp ε hε φ
  -- Scott's trick: bound minimal witness stages across all `a ∈ A` by a single ordinal `β`.
  let P_stage (a α : V) : Prop :=
    IsOrdinal α ∧ ∃ x ∈ vbStage B α, ∃ y : V, Rφ (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ booleanOrder B m c z
  have hPdef : ℒₛₑₜ-relation[V] P_stage :=
    vb_definable_stageWitness_rel B (booleanOrder B m c z) e hDefφ
  let LeastStage (a α : V) : Prop := P_stage a α ∧ ∀ β ∈ α, ¬ P_stage a β
  have hLeastDef : ℒₛₑₜ-relation[V] LeastStage := vb_definable_least_of_rel hPdef
  have hLeastExUniq : ∀ a ∈ A, ∃! α : V, LeastStage a α := by
    intro a haA
    obtain ⟨_, _, x, ⟨α₀, hα₀, hxα₀⟩, hax⟩ := (hD a).mp (hAD a haA)
    have hEx : ∃ α : V, IsOrdinal α ∧ P_stage a α :=
      ⟨α₀, hα₀, hα₀, x, hxα₀, _, (hSpecφ (x :> e) (fun i ↦ Fin.cases ⟨α₀, hα₀, hxα₀⟩ he i) _).mpr rfl,
        hax⟩
    have hPaDef : ℒₛₑₜ-predicate[V] (fun α ↦ P_stage a α) := vb_definable_rel_section hPdef a
    obtain ⟨α, hα, hPα, hMin⟩ := exists_least_ordinal_of_exists (P := fun α ↦ P_stage a α) hPaDef hEx
    refine ExistsUnique.intro α ⟨hPα, ?_⟩ ?_
    · intro γ hγα hPγ
      have hSub : α ⊆ γ := hMin γ hPγ.1 hPγ
      exact mem_irrefl γ (hSub γ hγα)
    · intro α' ⟨hPα', hMin'⟩
      have hα'Ord : IsOrdinal α' := hPα'.1
      rcases IsOrdinal.mem_trichotomy (α := α) (β := α') with hlt | hEq | hgt
      · exact False.elim (hMin' α hlt hPα)
      · exact hEq.symm
      · exact False.elim (mem_irrefl α' (hMin α' hPα'.1 hPα' α' hgt))
  obtain ⟨S, hS⟩ := replacement_exists_on A LeastStage hLeastDef hLeastExUniq
  have hSord : ∀ α ∈ S, IsOrdinal α := by
    intro α hαS
    obtain ⟨a, _, hLeast⟩ := (hS α).mp hαS
    exact hLeast.1.1
  let β := ⋃ˢ S
  have hβ : IsOrdinal β := IsOrdinal.sUnion hSord
  let W (a x : V) : Prop := ∃ y : V, Rφ (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ booleanOrder B m c z
  have hWdef : ℒₛₑₜ-relation[V] W := vb_definable_witnessMap_rel (booleanOrder B m c z) e hDefφ
  have hWex : ∀ a ∈ A, ∃ x ∈ vbStage B β, W a x := by
    intro a haA
    obtain ⟨α, hLeast, _⟩ := hLeastExUniq a haA
    have hαS : α ∈ S := (hS α).mpr ⟨a, haA, hLeast⟩
    obtain ⟨hαOrd, x, hxα, hWx⟩ := hLeast.1
    exact ⟨x, vbStage_mono B hαOrd hβ (subset_sUnion_of_mem hαS) x hxα, hWx⟩
  obtain ⟨f, hfFun, hfSpec⟩ := hAC.exists_function_of_definableRelation A (vbStage B β) W hWdef hWex
  refine ⟨A, f, hPart, ⟨A, vbStage B β, hfFun⟩, domain_eq_of_mem_function hfFun, ?_⟩
  intro a haA
  have hfaStage : f ‘ a ∈ vbStage B β :=
    range_subset_of_mem_function hfFun _ (value_mem_range hfFun haA)
  have hfaVB : InBooleanUniverse B (f ‘ a) := mem_vbStage_inBooleanUniverse hβ hfaStage
  obtain ⟨y, hRy, hay⟩ := hfSpec a haA
  rw [(hSpecφ ((f ‘ a) :> e) (fun i ↦ Fin.cases hfaVB he i) y).mp hRy] at hay
  exact ⟨hfaVB, hay⟩

/-- **Fullness of `V^B` (Maximum Principle)** (`ZF` + `HasChoice V`): for every formula
`φ : Semiformula ℒₛₑₜ ξ (n + 1)` and `V^B`-assignments `e, ε`, there exists a witness `u ∈ V^B`
such that `⟦∃⁰ φ⟧^{V^B}(e, ε) = ⟦φ⟧^{V^B}(u :> e, ε)`. -/
theorem vb_fullness {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ u : V, InBooleanUniverse B u ∧
      vbFormulaVal B j m c z o e ε (∃⁰ φ) = vbFormulaVal B j m c z o (u :> e) ε φ := by
  have hB := hComp.1
  let b₀ := vbFormulaVal B j m c z o e ε (∃⁰ φ)
  have hb₀ : b₀ ∈ B := vbFormulaVal_mem hComp he hε (∃⁰ φ)
  by_cases hb₀z : b₀ = z
  · refine ⟨∅, empty_inBooleanUniverse B, ?_⟩
    have hEmptyVB := empty_inBooleanUniverse B
    have hφ0B := vbFormulaVal_mem hComp (e := ∅ :> e) (fun i ↦ Fin.cases hEmptyVB he i) hε φ
    have hLe : ⟨vbFormulaVal B j m c z o (∅ :> e) ε φ, b₀⟩ₖ ∈ booleanOrder B m c z :=
      vbFormulaVal_inst_le_exs hComp he hε φ hEmptyVB
    change b₀ = vbFormulaVal B j m c z o (∅ :> e) ε φ
    rw [hb₀z] at hLe ⊢
    exact (hB.order_antisymm hφ0B hB.zero_mem hLe (hB.zero_le hφ0B)).symm
  · obtain ⟨A, f, hPart, hfFun, hfDom, hfSpec⟩ :=
      vb_exists_maximalAntichain_witnessMap hComp hAC he hε φ hb₀z
    obtain ⟨u, huV, huMix⟩ := vb_mixing hComp hPart.1.1 hPart.1.2.2 hfFun hfDom
      (fun a ha ↦ (hfSpec a ha).1)
    have hφuB := vbFormulaVal_mem hComp (e := u :> e) (fun i ↦ Fin.cases huV he i) hε φ
    -- Show `⟦φ(u, e)⟧^{V^B}` is an upper bound of `A`.
    have hUb : BooleanUpperBound B m c z A (vbFormulaVal B j m c z o (u :> e) ε φ) := by
      refine ⟨hφuB, fun a ha ↦ ?_⟩
      have haB := hPart.1.1 a ha
      have hfaV := (hfSpec a ha).1
      have hfaLe := (hfSpec a ha).2
      have hEqLe : ⟨a, vbEqVal B j m c z (f ‘ a) u⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_symm hComp hfaV huV]
        exact huMix a ha
      have hEfaB := vbEqVal_mem hComp hfaV huV
      have hφfaB := vbFormulaVal_mem hComp (e := (f ‘ a) :> e)
        (fun i ↦ Fin.cases hfaV he i) hε φ
      have hStep1 : ⟨a, m ‘ ⟨vbEqVal B j m c z (f ‘ a) u,
          vbFormulaVal B j m c z o ((f ‘ a) :> e) ε φ⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        hB.le_meet hEfaB hφfaB haB hEqLe hfaLe
      exact hB.order_trans haB (hB.meet_mem hEfaB hφfaB) hφuB hStep1
        (vbFormulaVal_congr_head hComp he hε hfaV huV φ)
    have hb₀Le : ⟨b₀, vbFormulaVal B j m c z o (u :> e) ε φ⟩ₖ ∈ booleanOrder B m c z :=
      hPart.2.2 (vbFormulaVal B j m c z o (u :> e) ε φ) hUb
    have huLeb₀ : ⟨vbFormulaVal B j m c z o (u :> e) ε φ, b₀⟩ₖ ∈ booleanOrder B m c z :=
      vbFormulaVal_inst_le_exs hComp he hε φ huV
    exact ⟨u, huV, hB.order_antisymm hb₀ hφuB hb₀Le huLeb₀⟩

/-- Dual form of fullness for universal quantifiers: there exists `u ∈ V^B` with
`⟦∀⁰ φ⟧^{V^B}(e, ε) = ⟦φ⟧^{V^B}(u :> e, ε)`. -/
theorem vb_fullness_all {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ u : V, InBooleanUniverse B u ∧
      vbFormulaVal B j m c z o e ε (∀⁰ φ) = vbFormulaVal B j m c z o (u :> e) ε φ := by
  have hB := hComp.1
  obtain ⟨u, huV, hExs⟩ := vb_fullness hComp hAC he hε (∼φ)
  have hNegAll : vbFormulaVal B j m c z o e ε (∃⁰ ∼φ) =
      c ‘ (vbFormulaVal B j m c z o e ε (∀⁰ φ)) :=
    vbFormulaVal_neg hComp he hε (∀⁰ φ)
  have hNegInst : vbFormulaVal B j m c z o (u :> e) ε (∼φ) =
      c ‘ (vbFormulaVal B j m c z o (u :> e) ε φ) :=
    vbFormulaVal_neg hComp (e := u :> e) (fun i ↦ Fin.cases huV he i) hε φ
  rw [hNegAll, hNegInst] at hExs
  have hC := congrArg (value c) hExs
  rw [hB.compl_involutive (vbFormulaVal_mem hComp he hε (∀⁰ φ)),
    hB.compl_involutive (vbFormulaVal_mem hComp (e := u :> e) (fun i ↦ Fin.cases huV he i) hε φ)] at hC
  exact ⟨u, huV, hC⟩

end LO.FirstOrder.SetTheory
