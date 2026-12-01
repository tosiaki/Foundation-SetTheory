module

public import Foundation.FirstOrder.SetTheory.BooleanUniverseLogic
public import Foundation.FirstOrder.SetTheory.BooleanUniverseCheck
public import Foundation.FirstOrder.SetTheory.BoundedSetConstructions
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
import Mathlib.Tactic.FinCases

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Zermelo Set Theory (`𝗭`) in the Boolean-Valued Universe `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]`,
choice-free), we prove that every axiom of Zermelo set theory `𝗭` evaluates to `o` in `V^B`:
1. **Empty set** (`vbModels_empty`): witnessed by `∅ ∈ V^B`.
2. **Extensionality** (`vbModels_extentionality`, already proved in `BooleanUniverseFullness`).
3. **Separation** (`vbSep`, `vbMemVal_vbSep`, `vbModels_separationSchema`): for `x ∈ V^B` and a
   formula `ψ`, the function with domain `domain x` and value `t ↦ x(t) ∧ ⟦ψ(t)⟧^{V^B}` satisfies
   `‖w ∈ y‖ = ‖w ∈ x‖ ∧ ⟦ψ(w)⟧^{V^B}`.
4. **Pairing** (`vbPair`, `vbSingleton`, `vbKPair`, `vbMemVal_vbPair`, `vbModels_pairing`): the
   constant-`o` function on `{x, y}` satisfies `‖w ∈ vbPair o x y‖ = ‖w = x‖ ∨ ‖w = y‖`.
5. **Union** (`vbUnionCover`, `vbFormulaVal_bex_mem_le_unionCover`, `vbModels_union`): the
   constant-`o` function on `⋃_{w ∈ dom x} dom w` covers `∃ w ∈ x, z ∈ w`, and Separation cuts it
   down to the exact union.
6. **Power set** (`vbPowerDomain`, `vbPower`, `vbPowerWitness`, `vbMemVal_vbPower`,
   `vbModels_power`): the constant-`o` function on `{f ∈ B ^ dom x | ∀ t ∈ dom x, f(t) ≤_B x(t)}`
   satisfies `‖z ∈ vbPower‖ = ⟦z ⊆ x⟧^{V^B}`, using the witness `f_z(t) = x(t) ∧ ‖t ∈ z‖` with
   `⟦z ⊆ x⟧^{V^B} ≤_B ‖z = f_z‖`.
7. **Infinity** (`boundedInductive`, `vbFormulaVal_boundedInductive_check_omega`,
   `vbModels_infinity`): `boundedInductive` is membership-bounded so `⟦boundedInductive(ω̌)⟧ = o`,
   yielding `Axiom.infinity` via Extensionality.
8. **Foundation / Regularity** (`vbModels_foundation`): by choosing a minimum-`vbRank` element
   `y ∈ V^B` with `c(⟦φ(x)⟧) ∧ ‖y ∈ x‖ ≠ z` and descending to `t ∈ domain y`.
9. **Combined Zermelo validity** (`vbModels_Z`): `VBModelsTheory B j m c z o 𝗭`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Part 1: Empty Set in `V^B` -/

theorem vbMemVal_empty {B j m c z o y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hy : InBooleanUniverse B y) :
    vbMemVal B j m c z y (∅ : V) = z := by
  have hB := hComp.1
  have hJoin := vbMemVal_isFamilyJoin hComp hy (empty_inBooleanUniverse B)
  apply hB.order_antisymm hJoin.1 hB.zero_mem _ (hB.zero_le hJoin.1)
  apply hJoin.2.2 z hB.zero_mem
  intro t ht
  obtain ⟨v, hv⟩ := mem_domain_iff.mp ht
  exact False.elim (not_mem_empty hv)

/-- **Axiom of Empty Set in `V^B`** (pure `ZF`). -/
theorem vbModels_empty {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o Axiom.empty := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.empty
  have hInst := vbFormulaVal_inst_le_exs hComp (e := ![]) (ε := Empty.elim)
    (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) (“e. ∀ y, y ∉ e” : Semisentence ℒₛₑₜ 1)
    (empty_inBooleanUniverse B)
  have hBody : vbFormulaVal B j m c z o (∅ :> ![]) Empty.elim
      (“e. ∀ y, y ∉ e” : Semisentence ℒₛₑₜ 1) = o := by
    have h1 : ∀ i : Fin 1, InBooleanUniverse B (((∅ : V) :> ![]) i) := fun i ↦ by
      fin_cases i; exact empty_inBooleanUniverse B
    rw [vbFormulaVal_all_eq_one_iff hComp h1 (fun a ↦ Empty.elim a)]
    intro y hy
    change c ‘ (vbMemVal B j m c z y (∅ : V)) = o
    rw [vbMemVal_empty hComp hy, hB.compl_zero]
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (e := ![]) (ε := Empty.elim)
      (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) _)
    hInst

/-! ### Part 2: Separation in `V^B` -/

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem vb_definable_unary_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation[V] (fun t v : V ↦ R (v :> t :> e)) := by
  let g : Fin (n + 2) → (Fin 2 → V) → V :=
    (fun w ↦ w 1) :> (fun w ↦ w 0) :> fun i _ ↦ e i
  have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact Language.DefinableFunction.projection (1 : Fin 2)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (0 : Fin 2)
      | succ j => exact Language.DefinableFunction.const (e j)
  have hs := Language.Definable.substitution hR hg
  apply hs.of_iff
  intro w
  dsimp only
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases <;> rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem vbSepPred_definable (R2 : V → V → Prop) (hR2 : ℒₛₑₜ-relation[V] R2) (m x : V) :
    ℒₛₑₜ-predicate[V] (fun p : V ↦
      ∃ v : V, R2 (kpair.π₁ p) v ∧ kpair.π₂ p = m ‘ ⟨x ‘ (kpair.π₁ p), v⟩ₖ) := by
  letI := hR2
  definability

/-- Given `x ∈ V^B` and a formula `ψ` with parameters `(e, ε)` in `V^B`, there exists `y ∈ V^B`
with `domain y = domain x` and `y ‘ t = m ‘ ⟨x ‘ t, ⟦ψ(t, e)⟧^{V^B}⟩ₖ` on `domain x`, satisfying
`‖w ∈ y‖ = ‖w ∈ x‖ ∧ ⟦ψ(w, e)⟧^{V^B}` for all `w ∈ V^B`. -/
theorem vbSep_exists {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (ψ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ y : V, InBooleanUniverse B y ∧ domain y = domain x ∧
      (∀ t ∈ domain x,
        y ‘ t = m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ) ∧
      (∀ w : V, InBooleanUniverse B w →
        vbMemVal B j m c z w y =
          m ‘ ⟨vbMemVal B j m c z w x, vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ) := by
  have hB := hComp.1
  obtain ⟨R, hR, hRSpec⟩ := (vbFormulaVal_mem_and_definable hComp ε hε ψ).2
  let R2 : V → V → Prop := fun t v ↦ R (v :> t :> e)
  have hR2 : ℒₛₑₜ-relation[V] R2 := vb_definable_unary_rel e hR
  let y : V := sep (domain x ×ˢ B)
    (fun p : V ↦ ∃ v : V, R2 (kpair.π₁ p) v ∧ kpair.π₂ p = m ‘ ⟨x ‘ (kpair.π₁ p), v⟩ₖ)
    (vbSepPred_definable R2 hR2 m x)
  have hyPair (t b : V) :
      ⟨t, b⟩ₖ ∈ y ↔
        t ∈ domain x ∧ b ∈ B ∧
          b = m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ := by
    simp only [y, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    constructor
    · rintro ⟨⟨ht, hb⟩, v, hRtv, hbEq⟩
      have htV := inBooleanUniverse_of_mem_domain hx ht
      have hvEq : v = vbFormulaVal B j m c z o (t :> e) ε ψ :=
        (hRSpec (t :> e) (fun i ↦ Fin.cases htV he i) v).mp hRtv
      exact ⟨ht, hb, by rw [hbEq, hvEq]⟩
    · rintro ⟨ht, hb, hbEq⟩
      have htV := inBooleanUniverse_of_mem_domain hx ht
      refine ⟨⟨ht, hb⟩, vbFormulaVal B j m c z o (t :> e) ε ψ, ?_, hbEq⟩
      exact (hRSpec (t :> e) (fun i ↦ Fin.cases htV he i) _).mpr rfl
  have hyFun : y ∈ B ^ (domain x) := by
    apply mem_function.intro sep_subset
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    refine ⟨m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ,
      (hyPair t _).mpr ⟨ht, hB.meet_mem hxtB hψtB, rfl⟩, ?_⟩
    intro b hb
    exact ((hyPair t b).mp hb).2.2
  have hyDom : domain y = domain x := domain_eq_of_mem_function hyFun
  have hyVal (t : V) (ht : t ∈ domain x) :
      y ‘ t = m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ := by
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    exact value_eq_of_kpair_mem hyFun ((hyPair t _).mpr ⟨ht, hB.meet_mem hxtB hψtB, rfl⟩)
  have hyVB : InBooleanUniverse B y :=
    inBooleanUniverse_of_function_to_carrier hyFun (fun t ht ↦ inBooleanUniverse_of_mem_domain hx ht)
  refine ⟨y, hyVB, hyDom, hyVal, ?_⟩
  intro w hw
  have hMwy := vbMemVal_mem hComp hw hyVB
  have hMwx := vbMemVal_mem hComp hw hx
  have hψwB := vbFormulaVal_mem hComp (e := w :> e) (fun i ↦ Fin.cases hw he i) hε ψ
  apply hB.order_antisymm hMwy (hB.meet_mem hMwx hψwB)
  · -- `‖w ∈ y‖ ≤_B ‖w ∈ x‖ ∧ ⟦ψ(w)⟧`:
    have hJoinY := vbMemVal_isFamilyJoin hComp hw hyVB
    rw [hyDom] at hJoinY
    apply hJoinY.2.2 _ (hB.meet_mem hMwx hψwB)
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hEwt := vbEqVal_mem hComp hw htV
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    dsimp only
    rw [hyVal t ht]
    apply hB.le_meet hMwx hψwB (hB.meet_mem hEwt (hB.meet_mem hxtB hψtB))
    · have h1 := hB.meet_mono hEwt hEwt (hB.meet_mem hxtB hψtB) hxtB
        (hB.order_refl hEwt) (hB.meet_le_left hxtB hψtB)
      exact hB.order_trans (hB.meet_mem hEwt (hB.meet_mem hxtB hψtB))
        (hB.meet_mem hEwt hxtB) hMwx h1 ((vbMemVal_isFamilyJoin hComp hw hx).2.1 t ht)
    · have h1 := hB.meet_mono hEwt hEwt (hB.meet_mem hxtB hψtB) hψtB
        (hB.order_refl hEwt) (hB.meet_le_right hxtB hψtB)
      have hCongr := vbFormulaVal_congr_head hComp he hε htV hw ψ
      rw [vbEqVal_symm hComp htV hw] at hCongr
      exact hB.order_trans (hB.meet_mem hEwt (hB.meet_mem hxtB hψtB))
        (hB.meet_mem hEwt hψtB) hψwB h1 hCongr
  · -- `‖w ∈ x‖ ∧ ⟦ψ(w)⟧ ≤_B ‖w ∈ y‖`:
    apply meet_vbMemVal_le_of_domain hComp hw hx hψwB hMwy
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hEwt := vbEqVal_mem hComp hw htV
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    have hProd := hB.meet_mem (hB.meet_mem hEwt hxtB) hψwB
    have hLeE : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ, vbEqVal B j m c z w t⟩ₖ ∈
        booleanOrder B m c z :=
      hB.order_trans hProd (hB.meet_mem hEwt hxtB) hEwt
        (hB.meet_le_left (hB.meet_mem hEwt hxtB) hψwB) (hB.meet_le_left hEwt hxtB)
    have hLeX : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ, x ‘ t⟩ₖ ∈
        booleanOrder B m c z :=
      hB.order_trans hProd (hB.meet_mem hEwt hxtB) hxtB
        (hB.meet_le_left (hB.meet_mem hEwt hxtB) hψwB) (hB.meet_le_right hEwt hxtB)
    have hLeΨt : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ,
          vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hProd (hB.meet_mem hEwt hψwB) hψtB
        (hB.le_meet hEwt hψwB hProd hLeE (hB.meet_le_right (hB.meet_mem hEwt hxtB) hψwB))
        (vbFormulaVal_congr_head hComp he hε hw htV ψ)
    have hToTerm : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ,
          m ‘ ⟨vbEqVal B j m c z w t, y ‘ t⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      rw [hyVal t ht]
      exact hB.le_meet hEwt (hB.meet_mem hxtB hψtB) hProd hLeE
        (hB.le_meet hxtB hψtB hProd hLeX hLeΨt)
    have hJoinY := vbMemVal_isFamilyJoin hComp hw hyVB
    have htY : t ∈ domain y := hyDom.symm ▸ ht
    exact hB.order_trans hProd (hB.meet_mem hEwt (vbVal_mem_carrier hyVB htY)) hMwy
      hToTerm (hJoinY.2.1 t htY)

/-- **Axiom Schema of Separation in `V^B`** (pure `ZF`). -/
theorem vbModels_separationSchema {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    VBModelsSentence B j m c z o (Axiom.separationSchema φ) := by
  have hB := hComp.1
  unfold VBModelsSentence Axiom.separationSchema
  rw [vbFormulaVal_univCl_eq_one_iff hComp]
  intro ε hε
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) hε]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  obtain ⟨y, hy, _, _, hMemY⟩ := vbSep_exists hComp hx (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
  have hInst := vbFormulaVal_inst_le_exs hComp hx1 hε
    (“y x. ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” : SyntacticSemiformula ℒₛₑₜ 2) hy
  have hBody : vbFormulaVal B j m c z o (y :> x :> ![]) ε
      (“y x. ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” : SyntacticSemiformula ℒₛₑₜ 2) = o := by
    have h2 : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦
      Fin.cases hy hx1 i
    rw [vbFormulaVal_all_eq_one_iff hComp h2 hε]
    intro w hw
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((w :> y :> x :> ![]) i) := fun i ↦
      Fin.cases hw h2 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h3 hε]
    have hRhs : vbFormulaVal B j m c z o (w :> y :> x :> ![]) ε
        (“z y x. z ∈ x ∧ !φ z” : SyntacticSemiformula ℒₛₑₜ 3) =
        m ‘ ⟨vbMemVal B j m c z w x, vbFormulaVal B j m c z o (w :> ![]) ε φ⟩ₖ := by
      rw [vbFormulaVal_and]
      congr 2
      change vbFormulaVal B j m c z o (w :> y :> x :> ![]) ε (φ ⇜ ![#0]) = _
      rw [vbFormulaVal_substs]
      congr 1
      funext i
      fin_cases i
      simp
    change vbMemVal B j m c z w y =
      vbFormulaVal B j m c z o (w :> y :> x :> ![]) ε
        (“z y x. z ∈ x ∧ !φ z” : SyntacticSemiformula ℒₛₑₜ 3)
    rw [hRhs]
    exact hMemY w hw
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le (vbFormulaVal_mem hComp hx1 hε _) hInst

/-! ### Part 3: Pairing and Internal Ordered Pairs in `V^B` -/

/-- The `V^B`-name for the unordered pair `{x, y}`: the constant-`o` function on `doubleton x y`. -/
noncomputable def vbPair (o x y : V) : V := vbConstOne o (doubleton x y)

/-- The `V^B`-name for the singleton `{x}`. -/
noncomputable def vbSingleton (o x : V) : V := vbPair o x x

/-- The `V^B`-name for the Kuratowski ordered pair `⟨x, y⟩ₖ = {{x}, {x, y}}`. -/
noncomputable def vbKPair (o x y : V) : V := vbPair o (vbSingleton o x) (vbPair o x y)

instance vbPair.definable : ℒₛₑₜ-function₃[V] vbPair := by
  unfold vbPair; definability

instance vbSingleton.definable : ℒₛₑₜ-function₂[V] vbSingleton := by
  unfold vbSingleton; definability

instance vbKPair.definable : ℒₛₑₜ-function₃[V] vbKPair := by
  unfold vbKPair; definability

theorem vbPair_inBooleanUniverse {B j m c z o x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    InBooleanUniverse B (vbPair o x y) :=
  vbConstOne_inBooleanUniverse hB (fun t ht ↦ by
    rcases mem_doubleton_iff.mp ht with rfl | rfl <;> assumption)

theorem vbSingleton_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbSingleton o x) :=
  vbPair_inBooleanUniverse hB hx hx

theorem vbKPair_inBooleanUniverse {B j m c z o x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    InBooleanUniverse B (vbKPair o x y) :=
  vbPair_inBooleanUniverse hB (vbSingleton_inBooleanUniverse hB hx)
    (vbPair_inBooleanUniverse hB hx hy)

/-- Exact membership in `vbPair o x y`: `‖w ∈ vbPair o x y‖ = ‖w = x‖ ∨ ‖w = y‖`. -/
theorem vbMemVal_vbPair {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    vbMemVal B j m c z w (vbPair o x y) =
      j ‘ ⟨vbEqVal B j m c z w x, vbEqVal B j m c z w y⟩ₖ := by
  have hB := hComp.1
  have hD : ∀ t ∈ doubleton x y, InBooleanUniverse B t := fun t ht ↦ by
    rcases mem_doubleton_iff.mp ht with rfl | rfl <;> assumption
  have hJoin := vbMemVal_vbConstOne_isFamilyJoin hComp hD hw
  have hEx := vbEqVal_mem hComp hw hx
  have hEy := vbEqVal_mem hComp hw hy
  apply hB.order_antisymm hJoin.1 (hB.join_mem hEx hEy)
  · apply hJoin.2.2 _ (hB.join_mem hEx hEy)
    intro t ht
    rcases mem_doubleton_iff.mp ht with rfl | rfl
    · exact hB.le_join_left hEx hEy
    · exact hB.le_join_right hEx hEy
  · exact hB.join_le hEx hEy hJoin.1
      (hJoin.2.1 x (mem_doubleton_iff.mpr (Or.inl rfl)))
      (hJoin.2.1 y (mem_doubleton_iff.mpr (Or.inr rfl)))

theorem vbMemVal_vbSingleton {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    vbMemVal B j m c z w (vbSingleton o x) = vbEqVal B j m c z w x := by
  rw [vbSingleton, vbMemVal_vbPair hComp hx hx hw, hComp.1.join_self (vbEqVal_mem hComp hw hx)]

/-- **Axiom of Pairing in `V^B`** (pure `ZF`). -/
theorem vbModels_pairing {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o Axiom.pairing := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.pairing
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  rw [vbFormulaVal_all_eq_one_iff hComp hx1 (fun a ↦ Empty.elim a)]
  intro y hy
  have hxy : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦ Fin.cases hy hx1 i
  have hpV := vbPair_inBooleanUniverse hB hx hy
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hxy (fun a ↦ Empty.elim a)
    (“z y x. ∀ w, w ∈ z ↔ w = x ∨ w = y” : Semisentence ℒₛₑₜ 3) hpV
  have hBody : vbFormulaVal B j m c z o (vbPair o x y :> y :> x :> ![]) Empty.elim
      (“z y x. ∀ w, w ∈ z ↔ w = x ∨ w = y” : Semisentence ℒₛₑₜ 3) = o := by
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((vbPair o x y :> y :> x :> ![]) i) := fun i ↦
      Fin.cases hpV hxy i
    rw [vbFormulaVal_all_eq_one_iff hComp h3 (fun a ↦ Empty.elim a)]
    intro w hw
    have h4 : ∀ i : Fin 4, InBooleanUniverse B ((w :> vbPair o x y :> y :> x :> ![]) i) :=
      fun i ↦ Fin.cases hw h3 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h4 (fun a ↦ Empty.elim a)]
    exact vbMemVal_vbPair hComp hx hy hw
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hxy (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 4: Union in `V^B` -/

/-- The union of the domains of all elements in `domain x`. -/
noncomputable def vbUnionDomain (x : V) : V :=
  {t ∈ ⋃ˢ (⋃ˢ (⋃ˢ (domain x))) ; ∃ w ∈ domain x, t ∈ domain w}

omit [V ⊧ₘ* 𝗭𝗙] in
theorem mem_vbUnionDomain_iff {x t : V} :
    t ∈ vbUnionDomain x ↔ ∃ w ∈ domain x, t ∈ domain w := by
  simp only [vbUnionDomain, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨w, hwx, htw⟩
    refine ⟨?_, w, hwx, htw⟩
    obtain ⟨b, htb⟩ := mem_domain_iff.mp htw
    have h1 : ⟨t, b⟩ₖ ∈ ⋃ˢ (domain x) := mem_sUnion_iff.mpr ⟨w, hwx, htb⟩
    have h2 : ({t} : V) ∈ ⋃ˢ (⋃ˢ (domain x)) :=
      mem_sUnion_iff.mpr ⟨⟨t, b⟩ₖ, h1, by simp [kpair, pair_eq_doubleton]⟩
    exact mem_sUnion_iff.mpr ⟨{t}, h2, mem_singleton_iff.mpr rfl⟩

/-- The constant-`o` covering name on `⋃_{w ∈ dom x} dom w`. -/
noncomputable def vbUnionCover (o x : V) : V := vbConstOne o (vbUnionDomain x)

theorem vbUnionCover_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbUnionCover o x) :=
  vbConstOne_inBooleanUniverse hB (fun t ht ↦ by
    obtain ⟨w, hwx, htw⟩ := mem_vbUnionDomain_iff.mp ht
    exact inBooleanUniverse_of_mem_domain (inBooleanUniverse_of_mem_domain hx hwx) htw)

/-- For every `x, z ∈ V^B`, `⟦∃ w ∈ x, z ∈ w⟧^{V^B} ≤_B ‖z ∈ vbUnionCover o x‖`. -/
theorem vbFormulaVal_bex_mem_le_unionCover {B j m c z o x u : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hu : InBooleanUniverse B u) :
    ⟨vbFormulaVal B j m c z o (u :> ![x]) Empty.elim
        (membershipBex #1 (Semiformula.rel Language.Set.Rel.mem ![#1, #0])),
     vbMemVal B j m c z u (vbUnionCover o x)⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hD : ∀ t ∈ vbUnionDomain x, InBooleanUniverse B t := fun t ht ↦ by
    obtain ⟨w, hwx, htw⟩ := mem_vbUnionDomain_iff.mp ht
    exact inBooleanUniverse_of_mem_domain (inBooleanUniverse_of_mem_domain hx hwx) htw
  have hCovVB := vbUnionCover_inBooleanUniverse hB hx
  have hMuCov := vbMemVal_mem hComp hu hCovVB
  have hux : ∀ i : Fin 2, InBooleanUniverse B ((u :> ![x]) i) := fun i ↦ by
    fin_cases i
    · exact hu
    · exact hx
  have hJoin := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) hux
    (fun a ↦ Empty.elim a) #1 (Semiformula.rel Language.Set.Rel.mem ![#1, #0])
  dsimp only [Semiterm.val_bvar, Matrix.cons_val_succ, Matrix.cons_val_zero] at hJoin
  apply hJoin.2.2 _ hMuCov
  intro w hwx
  have hwV := inBooleanUniverse_of_mem_domain hx hwx
  have hxwB := vbVal_mem_carrier hx hwx
  change ⟨m ‘ ⟨x ‘ w, vbMemVal B j m c z u w⟩ₖ,
    vbMemVal B j m c z u (vbUnionCover o x)⟩ₖ ∈ booleanOrder B m c z
  rw [hB.meet_comm hxwB (vbMemVal_mem hComp hu hwV)]
  apply meet_vbMemVal_le_of_domain hComp hu hwV hxwB hMuCov
  intro t htw
  have htV := inBooleanUniverse_of_mem_domain hwV htw
  have hEut := vbEqVal_mem hComp hu htV
  have hwtB := vbVal_mem_carrier hwV htw
  have htDom : t ∈ vbUnionDomain x := mem_vbUnionDomain_iff.mpr ⟨w, hwx, htw⟩
  have hLeE : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z u t, w ‘ t⟩ₖ, x ‘ w⟩ₖ,
      vbEqVal B j m c z u t⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans (hB.meet_mem (hB.meet_mem hEut hwtB) hxwB) (hB.meet_mem hEut hwtB) hEut
      (hB.meet_le_left (hB.meet_mem hEut hwtB) hxwB) (hB.meet_le_left hEut hwtB)
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hEut hwtB) hxwB) hEut hMuCov hLeE
    (vbEqVal_le_vbMemVal_vbConstOne hComp hD hu htDom)

/-- **Axiom of Union in `V^B`** (pure `ZF`): obtained by applying Separation to `vbUnionCover o x`. -/
theorem vbModels_union {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o Axiom.union := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.union
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  have hCovVB := vbUnionCover_inBooleanUniverse hB hx
  let ψ : Semisentence ℒₛₑₜ 2 :=
    membershipBex #1 (Semiformula.rel Language.Set.Rel.mem ![#1, #0])
  obtain ⟨y, hy, _, _, hMemY⟩ :=
    vbSep_exists hComp hCovVB (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) ψ
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
    (“y x. ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 2) hy
  have hBody : vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim
      (“y x. ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 2) = o := by
    have h2 : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦ Fin.cases hy hx1 i
    rw [vbFormulaVal_all_eq_one_iff hComp h2 (fun a ↦ Empty.elim a)]
    intro u hu
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((u :> y :> x :> ![]) i) := fun i ↦
      Fin.cases hu h2 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h3 (fun a ↦ Empty.elim a)]
    have hRhsEq : vbFormulaVal B j m c z o (u :> y :> x :> ![]) Empty.elim
        (“z y x. ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 3) =
        vbFormulaVal B j m c z o (u :> x :> ![]) Empty.elim ψ := by
      simp only [ψ, membershipBex, Semiformula.bexsMem, vbFormulaVal_exs]
      congr 1
    change vbMemVal B j m c z u y =
      vbFormulaVal B j m c z o (u :> y :> x :> ![]) Empty.elim
        (“z y x. ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 3)
    rw [hRhsEq, hMemY u hu]
    have hux : ∀ i : Fin 2, InBooleanUniverse B ((u :> x :> ![]) i) := fun i ↦ Fin.cases hu hx1 i
    have hψB := vbFormulaVal_mem hComp (ε := Empty.elim) hux (fun a ↦ Empty.elim a) ψ
    have hMuCov := vbMemVal_mem hComp hu hCovVB
    have hLe : ⟨vbFormulaVal B j m c z o (u :> x :> ![]) Empty.elim ψ,
        vbMemVal B j m c z u (vbUnionCover o x)⟩ₖ ∈ booleanOrder B m c z := by
      have hArr : (u :> x :> (![] : Fin 0 → V)) = (u :> ![x]) := by
        funext i; fin_cases i <;> rfl
      rw [hArr]
      exact vbFormulaVal_bex_mem_le_unionCover hComp hx hu
    rw [hB.meet_comm hMuCov hψB]
    exact hB.order_antisymm (hB.meet_mem hψB hMuCov) hψB
      (hB.meet_le_left hψB hMuCov)
      (hB.le_meet hψB hMuCov hψB (hB.order_refl hψB) hLe)
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 5: Power Set in `V^B` -/

noncomputable def vbPowerDomainAux (B O x : V) : V :=
  {f ∈ B ^ (domain x) ; ∀ t ∈ domain x, ⟨f ‘ t, x ‘ t⟩ₖ ∈ O}

/-- The domain of the power-set name for `x ∈ V^B`: all functions `f ∈ B ^ (domain x)` with
`f(t) ≤_B x(t)` on `domain x`. -/
noncomputable def vbPowerDomain (B m c z x : V) : V :=
  vbPowerDomainAux B (booleanOrder B m c z) x

omit [V ⊧ₘ* 𝗭𝗙] in
theorem mem_vbPowerDomain_iff {B m c z x f : V} :
    f ∈ vbPowerDomain B m c z x ↔
      f ∈ B ^ (domain x) ∧ ∀ t ∈ domain x, ⟨f ‘ t, x ‘ t⟩ₖ ∈ booleanOrder B m c z := by
  simp [vbPowerDomain, vbPowerDomainAux]

/-- The `V^B`-name for the power set of `x ∈ V^B`: constant-`o` on `vbPowerDomain B m c z x`. -/
noncomputable def vbPower (B m c z o x : V) : V :=
  vbConstOne o (vbPowerDomain B m c z x)

theorem vbPowerDomain_inBooleanUniverse {B m c z x f : V}
    (hx : InBooleanUniverse B x) (hf : f ∈ vbPowerDomain B m c z x) :
    InBooleanUniverse B f :=
  inBooleanUniverse_of_function_to_carrier (mem_vbPowerDomain_iff.mp hf).1
    (fun _ ht ↦ inBooleanUniverse_of_mem_domain hx ht)

theorem vbPower_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbPower B m c z o x) :=
  vbConstOne_inBooleanUniverse hB (fun _ hf ↦ vbPowerDomain_inBooleanUniverse hx hf)

/-- Every `f ∈ vbPowerDomain B m c z x` satisfies `⟦f ⊆ x⟧^{V^B} = o`. -/
theorem vbFormulaVal_subset_of_mem_vbPowerDomain {B j m c z o x f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hf : f ∈ vbPowerDomain B m c z x) :
    vbFormulaVal B j m c z o ![f, x] Empty.elim isSubsetOf = o := by
  have hB := hComp.1
  have hfV := vbPowerDomain_inBooleanUniverse hx hf
  have hfx : ∀ i : Fin 2, InBooleanUniverse B ((![f, x] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hfV
    · exact hx
  have hfFun : f ∈ B ^ (domain x) := (mem_vbPowerDomain_iff.mp hf).1
  have hfLe : ∀ t ∈ domain x, ⟨f ‘ t, x ‘ t⟩ₖ ∈ booleanOrder B m c z := (mem_vbPowerDomain_iff.mp hf).2
  have hfDom : domain f = domain x := domain_eq_of_mem_function hfFun
  have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) hfx
    (fun a ↦ Empty.elim a) #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #2])
  dsimp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet
  change vbFormulaVal B j m c z o ![f, x] Empty.elim
    (membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #2])) = o
  apply hB.eq_one_of_one_le hMeet.1
  apply hMeet.2.2 o hB.one_mem
  intro t ht
  have htX : t ∈ domain x := hfDom ▸ ht
  have htV := inBooleanUniverse_of_mem_domain hx htX
  have hftB := vbVal_mem_carrier hfV ht
  have hxtB := vbVal_mem_carrier hx htX
  have hMtx := vbMemVal_mem hComp htV hx
  change ⟨o, j ‘ ⟨c ‘ (f ‘ t), vbMemVal B j m c z t x⟩ₖ⟩ₖ ∈ booleanOrder B m c z
  have hLeM : ⟨f ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hftB hxtB hMtx (hfLe t htX) (vbMemVal_ge_val hComp hx htX)
  rw [(hB.join_compl_eq_one_iff hftB hMtx).mpr hLeM]
  exact hB.order_refl hB.one_mem

/-- For any `w ∈ V^B`, the canonical witness `f_w ∈ vbPowerDomain B m c z x` defined on
`domain x` by `f_w(t) = x(t) ∧ ‖t ∈ w‖`. -/
noncomputable def vbPowerWitness (B j m c z x w : V) : V :=
  letI := vbMemVal.definable B j m c z
  {p ∈ domain x ×ˢ B ; kpair.π₂ p = m ‘ ⟨x ‘ (kpair.π₁ p), vbMemVal B j m c z (kpair.π₁ p) w⟩ₖ}

theorem vbPowerWitness_mem_powerDomain {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    vbPowerWitness B j m c z x w ∈ vbPowerDomain B m c z x ∧
      ∀ t ∈ domain x,
        (vbPowerWitness B j m c z x w) ‘ t = m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ := by
  have hB := hComp.1
  let f := vbPowerWitness B j m c z x w
  have hfPair (t b : V) :
      ⟨t, b⟩ₖ ∈ f ↔ t ∈ domain x ∧ b ∈ B ∧ b = m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ := by
    letI := vbMemVal.definable B j m c z
    simp only [f, vbPowerWitness, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    tauto
  have hfFun : f ∈ B ^ (domain x) := by
    apply mem_function.intro sep_subset
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hMtw := vbMemVal_mem hComp htV hw
    refine ⟨m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ,
      (hfPair t _).mpr ⟨ht, hB.meet_mem hxtB hMtw, rfl⟩, ?_⟩
    intro b hb
    exact ((hfPair t b).mp hb).2.2
  have hfVal (t : V) (ht : t ∈ domain x) :
      f ‘ t = m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ := by
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hMtw := vbMemVal_mem hComp htV hw
    exact value_eq_of_kpair_mem hfFun ((hfPair t _).mpr ⟨ht, hB.meet_mem hxtB hMtw, rfl⟩)
  refine ⟨mem_vbPowerDomain_iff.mpr ⟨hfFun, ?_⟩, hfVal⟩
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hx ht
  rw [hfVal t ht]
  exact hB.meet_le_left (vbVal_mem_carrier hx ht) (vbMemVal_mem hComp htV hw)

/-- Key inequality for the Power Set axiom: for every `x, w ∈ V^B`,
`⟦w ⊆ x⟧^{V^B} ≤_B ‖w = vbPowerWitness B j m c z x w‖`. -/
theorem vbSubset_le_eqVal_powerWitness {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    ⟨vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf,
     vbEqVal B j m c z w (vbPowerWitness B j m c z x w)⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  let f := vbPowerWitness B j m c z x w
  obtain ⟨hfDomMem, hfVal⟩ := vbPowerWitness_mem_powerDomain hComp hx hw
  have hfFun : f ∈ B ^ (domain x) := (mem_vbPowerDomain_iff.mp hfDomMem).1
  have hfDom : domain f = domain x := domain_eq_of_mem_function hfFun
  have hfV : InBooleanUniverse B f := vbPowerDomain_inBooleanUniverse hx hfDomMem
  have hwx : ∀ i : Fin 2, InBooleanUniverse B ((![w, x] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hw
    · exact hx
  have hSubB := vbFormulaVal_mem hComp (ε := Empty.elim) hwx (fun a ↦ Empty.elim a) isSubsetOf
  -- First half: `vbSubVal f w = o`
  have hSubFW : vbSubVal B j m c z f w = o := by
    have hMeet := vbSubVal_isFamilyMeet hComp hfV hw
    rw [hfDom] at hMeet
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hMtw := vbMemVal_mem hComp htV hw
    dsimp only
    rw [hfVal t ht, (hB.join_compl_eq_one_iff (hB.meet_mem hxtB hMtw) hMtw).mpr
      (hB.meet_le_right hxtB hMtw)]
    exact hB.order_refl hB.one_mem
  -- Second half: `⟦w ⊆ x⟧ ≤_B vbSubVal w f`
  have hLeWF : ⟨vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf,
      vbSubVal B j m c z w f⟩ₖ ∈ booleanOrder B m c z := by
    have hMeetSub := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) hwx
      (fun a ↦ Empty.elim a) #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #2])
    dsimp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeetSub
    apply (vbSubVal_isFamilyMeet hComp hw hfV).2.2 _ hSubB
    intro s hs
    have hsV := inBooleanUniverse_of_mem_domain hw hs
    have hwsB := vbVal_mem_carrier hw hs
    have hMsx := vbMemVal_mem hComp hsV hx
    have hMsf := vbMemVal_mem hComp hsV hfV
    have hInst : ⟨vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf,
        j ‘ ⟨c ‘ (w ‘ s), vbMemVal B j m c z s x⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      hMeetSub.2.1 s hs
    have hStep : ⟨j ‘ ⟨c ‘ (w ‘ s), vbMemVal B j m c z s x⟩ₖ,
        j ‘ ⟨c ‘ (w ‘ s), vbMemVal B j m c z s f⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      apply hB.join_le (hB.compl_mem hwsB) hMsx (hB.join_mem (hB.compl_mem hwsB) hMsf)
        (hB.le_join_left (hB.compl_mem hwsB) hMsf)
      apply (hB.meet_le_iff_le_compl_join hwsB hMsx hMsf).mp
      rw [hB.meet_comm hwsB hMsx]
      apply meet_vbMemVal_le_of_domain hComp hsV hx hwsB hMsf
      intro t ht
      have htV := inBooleanUniverse_of_mem_domain hx ht
      have hEst := vbEqVal_mem hComp hsV htV
      have hxtB := vbVal_mem_carrier hx ht
      have hMsw := vbMemVal_mem hComp hsV hw
      have hMtw := vbMemVal_mem hComp htV hw
      have hProd := hB.meet_mem (hB.meet_mem hEst hxtB) hwsB
      have hLeE : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          vbEqVal B j m c z s t⟩ₖ ∈ booleanOrder B m c z :=
        hB.order_trans hProd (hB.meet_mem hEst hxtB) hEst
          (hB.meet_le_left (hB.meet_mem hEst hxtB) hwsB) (hB.meet_le_left hEst hxtB)
      have hLeX : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ, x ‘ t⟩ₖ ∈
          booleanOrder B m c z :=
        hB.order_trans hProd (hB.meet_mem hEst hxtB) hxtB
          (hB.meet_le_left (hB.meet_mem hEst hxtB) hwsB) (hB.meet_le_right hEst hxtB)
      have hLeMsw : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          vbMemVal B j m c z s w⟩ₖ ∈ booleanOrder B m c z :=
        hB.order_trans hProd hwsB hMsw
          (hB.meet_le_right (hB.meet_mem hEst hxtB) hwsB) (vbMemVal_ge_val hComp hw hs)
      have hLeMtw : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          vbMemVal B j m c z t w⟩ₖ ∈ booleanOrder B m c z :=
        hB.order_trans hProd (hB.meet_mem hMsw hEst) hMtw
          (hB.le_meet hMsw hEst hProd hLeMsw hLeE)
          (vbMemVal_congr_left hComp hsV hw htV)
      have hToTerm : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          m ‘ ⟨vbEqVal B j m c z s t, f ‘ t⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [hfVal t ht]
        exact hB.le_meet hEst (hB.meet_mem hxtB hMtw) hProd hLeE
          (hB.le_meet hxtB hMtw hProd hLeX hLeMtw)
      have htF : t ∈ domain f := hfDom.symm ▸ ht
      exact hB.order_trans hProd (hB.meet_mem hEst (vbVal_mem_carrier hfV htF)) hMsf
        hToTerm ((vbMemVal_isFamilyJoin hComp hsV hfV).2.1 t htF)
    exact hB.order_trans hSubB (hB.join_mem (hB.compl_mem hwsB) hMsx)
      (hB.join_mem (hB.compl_mem hwsB) hMsf) hInst hStep
  rw [vbEqVal_eq_meet_sub hComp hw hfV, hSubFW,
    hB.meet_one (vbSubVal_mem hComp hw hfV)]
  exact hLeWF

/-- Exact membership in `vbPower B m c z o x`: `‖w ∈ vbPower‖ = ⟦w ⊆ x⟧^{V^B}`. -/
theorem vbMemVal_vbPower {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    vbMemVal B j m c z w (vbPower B m c z o x) =
      vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf := by
  have hB := hComp.1
  have hD : ∀ f ∈ vbPowerDomain B m c z x, InBooleanUniverse B f :=
    fun _ hf ↦ vbPowerDomain_inBooleanUniverse hx hf
  have hPowV := vbPower_inBooleanUniverse hB hx
  have hMwPow := vbMemVal_mem hComp hw hPowV
  have hwx : ∀ i : Fin 2, InBooleanUniverse B ((![w, x] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hw
    · exact hx
  have hSubB := vbFormulaVal_mem hComp (ε := Empty.elim) hwx (fun a ↦ Empty.elim a) isSubsetOf
  apply hB.order_antisymm hMwPow hSubB
  · -- `‖w ∈ vbPower‖ ≤_B ⟦w ⊆ x⟧`
    have hJoin := vbMemVal_vbConstOne_isFamilyJoin hComp hD hw
    apply hJoin.2.2 _ hSubB
    intro f hf
    have hfV := hD f hf
    have hEwf := vbEqVal_mem hComp hw hfV
    have hCongr := vbFormulaVal_congr_head hComp (e := ![x]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i; exact hx) (fun a ↦ Empty.elim a) hfV hw isSubsetOf
    have hConsF : (f :> ![x]) = ![f, x] := by funext i; fin_cases i <;> rfl
    have hConsW : (w :> ![x]) = ![w, x] := by funext i; fin_cases i <;> rfl
    rw [hConsF, hConsW, vbFormulaVal_subset_of_mem_vbPowerDomain hComp hx hf,
      vbEqVal_symm hComp hfV hw, hB.meet_one hEwf] at hCongr
    exact hCongr
  · -- `⟦w ⊆ x⟧ ≤_B ‖w ∈ vbPower‖`
    let f := vbPowerWitness B j m c z x w
    have hfMem : f ∈ vbPowerDomain B m c z x :=
      (vbPowerWitness_mem_powerDomain hComp hx hw).1
    have hfV := hD f hfMem
    exact hB.order_trans hSubB (vbEqVal_mem hComp hw hfV) hMwPow
      (vbSubset_le_eqVal_powerWitness hComp hx hw)
      (vbEqVal_le_vbMemVal_vbConstOne hComp hD hw hfMem)

/-- **Axiom of Power Set in `V^B`** (pure `ZF`). -/
theorem vbModels_power {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o Axiom.power := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.power
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  have hPowV := vbPower_inBooleanUniverse hB hx
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
    (“y x. ∀ z, z ∈ y ↔ z ⊆ x” : Semisentence ℒₛₑₜ 2) hPowV
  have hBody : vbFormulaVal B j m c z o (vbPower B m c z o x :> x :> ![]) Empty.elim
      (“y x. ∀ z, z ∈ y ↔ z ⊆ x” : Semisentence ℒₛₑₜ 2) = o := by
    have h2 : ∀ i : Fin 2, InBooleanUniverse B ((vbPower B m c z o x :> x :> ![]) i) :=
      fun i ↦ Fin.cases hPowV hx1 i
    rw [vbFormulaVal_all_eq_one_iff hComp h2 (fun a ↦ Empty.elim a)]
    intro w hw
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((w :> vbPower B m c z o x :> x :> ![]) i) :=
      fun i ↦ Fin.cases hw h2 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h3 (fun a ↦ Empty.elim a)]
    have hRhs : vbFormulaVal B j m c z o (w :> vbPower B m c z o x :> x :> ![]) Empty.elim
        (“z y x. z ⊆ x” : Semisentence ℒₛₑₜ 3) =
        vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf := by
      change vbFormulaVal B j m c z o (w :> vbPower B m c z o x :> x :> ![]) Empty.elim
        (isSubsetOf ⇜ ![#0, #2]) = _
      rw [vbFormulaVal_substs]
      congr 1
      funext i
      fin_cases i <;> rfl
    change vbMemVal B j m c z w (vbPower B m c z o x) =
      vbFormulaVal B j m c z o (w :> vbPower B m c z o x :> x :> ![]) Empty.elim
        (“z y x. z ⊆ x” : Semisentence ℒₛₑₜ 3)
    rw [hRhs]
    exact vbMemVal_vbPower hComp hx hw
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 6: Axiom of Infinity in `V^B` -/

/-- Membership-bounded inductive-set predicate:
`(∃ e ∈ I, ∀ y ∈ e, ⊥) ∧ (∀ x ∈ I, ∃ x' ∈ I, x' = insert x x)`. -/
def boundedInductive : Semisentence ℒₛₑₜ 1 :=
  membershipBex #0 (membershipBall #0 ⊥) ⋏
  membershipBall #0 (membershipBex #1 (boundedInsertGraph #0 #1 #1))

theorem boundedInductive_membershipBounded : IsMembershipBounded boundedInductive :=
  .and (.bex #0 (.ball #0 .falsum))
    (.ball #0 (.bex #1 (boundedInsertGraph_membershipBounded #0 #1 #1)))

/-- The check name `ω̌` satisfies the membership-bounded inductive-set formula with value `o`. -/
theorem vbFormulaVal_boundedInductive_check_omega {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    vbFormulaVal B j m c z o ![vbCheck o (ω : V)] Empty.elim boundedInductive = o := by
  have hEval : Semiformula.Evalm V ![((ω : V))] Empty.elim boundedInductive := by
    have hIff : Semiformula.Evalm V ![((ω : V))] Empty.elim boundedInductive ↔
        (∃ e ∈ (ω : V), ∀ y ∈ e, False) ∧ ∀ x ∈ (ω : V), ∃ x' ∈ (ω : V), x' = insert x x := by
      simp [boundedInductive, eval_boundedInsertGraph_iff]
    exact hIff.mpr ⟨⟨∅, empty_mem_ω, fun y hy ↦ not_mem_empty hy⟩,
      fun x hx ↦ ⟨succ x, ω_succ_closed hx, rfl⟩⟩
  have hAbs := (boundedInductive_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hComp
    ![((ω : V))] Empty.elim).mp hEval
  have hComp1 : (vbCheck o ∘ ![((ω : V))]) = ![vbCheck o (ω : V)] := by
    funext i; fin_cases i; rfl
  have hCompE : (vbCheck o ∘ Empty.elim) = Empty.elim := by
    funext a; exact Empty.elim a
  rwa [hComp1, hCompE] at hAbs

/-- **Axiom of Infinity in `V^B`** (pure `ZF`): from `⟦boundedInductive(ω̌)⟧ = o` and
Extensionality. -/
theorem vbModels_infinity {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o Axiom.infinity := by
  have hB := hComp.1
  have hExInd : VBModelsSentence B j m c z o (∃⁰ boundedInductive) := by
    unfold VBModelsSentence vbFormulaValSentence
    have hInst := vbFormulaVal_inst_le_exs hComp (e := ![]) (ε := Empty.elim)
      (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) boundedInductive
      (vbCheck_inBooleanUniverse hB (ω : V))
    have hCons : (vbCheck o (ω : V) :> (![] : Fin 0 → V)) = ![vbCheck o (ω : V)] := by
      funext i; fin_cases i; rfl
    rw [hCons, vbFormulaVal_boundedInductive_check_omega hComp] at hInst
    exact hB.eq_one_of_one_le
      (vbFormulaVal_mem hComp (e := ![]) (ε := Empty.elim)
        (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) _) hInst
  let T : SetTheory := (𝗘𝗤 : Theory ℒₛₑₜ) + {Axiom.extentionality} + {∃⁰ boundedInductive}
  haveI : 𝗘𝗤 ⪯ T :=
    Entailment.WeakerThan.trans
      (inferInstanceAs ((𝗘𝗤 : Theory ℒₛₑₜ) ⪯ (𝗘𝗤 : Theory ℒₛₑₜ) + {Axiom.extentionality}))
      (inferInstanceAs (((𝗘𝗤 : Theory ℒₛₑₜ) + {Axiom.extentionality}) ⪯ T))
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add
      (vbModelsTheory_add (vbModels_eqAxiom hComp)
        (vbModelsTheory_singleton (vbModels_extentionality hComp)))
      (vbModelsTheory_singleton hExInd)
  apply vb_models_of_models hComp T hT Axiom.infinity
  intro M _ _ hM
  have hExt : ∀ a b : M, a = b ↔ ∀ z : M, z ∈ a ↔ z ∈ b := by
    have h := ModelsTheory.models M (show Axiom.extentionality ∈ T from
      Or.inl (Or.inr (Set.mem_singleton _)))
    simpa [models_iff, Axiom.extentionality] using h
  have hInd' : ∃ I : M, (∃ e₀ ∈ I, ∀ y ∈ e₀, False) ∧
      (∀ x ∈ I, ∃ x₀ ∈ I, x ∈ x₀ ∧ (∀ w ∈ x, w ∈ x₀) ∧ ∀ w ∈ x₀, w = x ∨ w ∈ x) := by
    simpa [models_iff, boundedInductive, boundedInsertGraph] using
      ModelsTheory.models M (show (∃⁰ boundedInductive) ∈ T from Or.inr (Set.mem_singleton _))
  obtain ⟨I, ⟨e₀, he₀I, he₀Empty⟩, hSuccI⟩ := hInd'
  suffices H : ∃ I : M, (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
      (∀ x ∈ I, ∀ x' : M, (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I) by
    simpa [models_iff, Axiom.infinity, isEmpty, isSucc] using H
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have heEq : e = e₀ := (hExt e e₀).mpr fun y ↦
      ⟨fun hye ↦ (he y hye).elim, fun hye₀ ↦ (he₀Empty y hye₀).elim⟩
    rwa [heEq]
  · intro x hxI x' hx'
    obtain ⟨x₀, hx₀I, hxx₀, hxSub, hx₀Bound⟩ := hSuccI x hxI
    have hx'Eq : x' = x₀ := (hExt x' x₀).mpr fun z ↦ by
      rw [hx' z]
      constructor
      · rintro (rfl | hzx)
        · exact hxx₀
        · exact hxSub z hzx
      · exact hx₀Bound z
    rwa [hx'Eq]

/-! ### Part 7: Axiom of Foundation (Regularity) in `V^B` -/

/-- **Axiom of Foundation (Regularity) in `V^B`** (pure `ZF`). -/
theorem vbModels_foundation {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o Axiom.foundation := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.foundation
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  let ψ : Semisentence ℒₛₑₜ 1 := “x. !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”
  change vbFormulaVal B j m c z o (x :> ![]) Empty.elim ψ = o
  by_contra hNeOne
  have hψB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) ψ
  let b := c ‘ (vbFormulaVal B j m c z o (x :> ![]) Empty.elim ψ)
  have hbB : b ∈ B := hB.compl_mem hψB
  have hbNeZ : b ≠ z := by
    intro hbZ
    apply hNeOne
    have hcc := congrArg (fun u ↦ c ‘ u) hbZ
    dsimp only [b] at hcc
    rw [hB.compl_involutive hψB, hB.compl_zero] at hcc
    exact hcc
  -- Unfold `ψ = !isNonempty x ➝ E`
  let φN : Semisentence ℒₛₑₜ 1 := “x. !isNonempty x”
  let φE : Semisentence ℒₛₑₜ 1 := “x. ∃ y ∈ x, ∀ z ∈ x, z ∉ y”
  have hNB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) φN
  have hEB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) φE
  have hbEq : b = m ‘ ⟨vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN,
      c ‘ (vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE)⟩ₖ := by
    change c ‘ (vbFormulaVal B j m c z o (x :> ![]) Empty.elim (φN ➝ φE)) = _
    rw [vbFormulaVal_imp hComp hx1 (fun a ↦ Empty.elim a) φN φE,
      hB.deMorgan_join (hB.compl_mem hNB) hEB, hB.compl_involutive hNB]
  have hbLeN : ⟨b, vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN⟩ₖ ∈ booleanOrder B m c z := by
    rw [hbEq]; exact hB.meet_le_left hNB (hB.compl_mem hEB)
  have hbLeCE : ⟨b, c ‘ (vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE)⟩ₖ ∈
      booleanOrder B m c z := by
    rw [hbEq]; exact hB.meet_le_right hNB (hB.compl_mem hEB)
  have hMeetBE : m ‘ ⟨b, vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE⟩ₖ = z := by
    apply hB.order_antisymm (hB.meet_mem hbB hEB) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hbB hEB))
    have h1 := hB.meet_mono hbB (hB.compl_mem hEB) hEB hEB hbLeCE (hB.order_refl hEB)
    rw [hB.meet_comm (hB.compl_mem hEB) hEB, hB.meet_compl hEB] at h1
    exact h1
  -- There exists `w ∈ V^B` with `b ∧ ‖w ∈ x‖ ≠ z`.
  have hExWitness : ∃ w : V, InBooleanUniverse B w ∧ m ‘ ⟨b, vbMemVal B j m c z w x⟩ₖ ≠ z := by
    by_contra hNone
    push_neg at hNone
    have hNLeCb : ⟨vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN, c ‘ b⟩ₖ ∈
        booleanOrder B m c z := by
      have hJoinN := vbFormulaVal_exs_isClassJoin hComp (ε := Empty.elim) hx1
        (fun a ↦ Empty.elim a) (Semiformula.rel Language.Set.Rel.mem ![#0, #1])
      have hφNEq : vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN =
          vbFormulaVal B j m c z o (x :> ![]) Empty.elim
            (∃⁰ (Semiformula.rel Language.Set.Rel.mem ![#0, #1])) := by
        change vbFormulaVal B j m c z o (x :> ![]) Empty.elim (isNonempty ⇜ ![#0]) = _
        rw [vbFormulaVal_substs]
        congr 1
        funext i; fin_cases i; simp
      rw [hφNEq]
      apply hJoinN.2.2 (c ‘ b) (hB.compl_mem hbB)
      intro w hw
      have hMwx := vbMemVal_mem hComp hw hx
      have hZero := hNone w hw
      change ⟨vbMemVal B j m c z w x, c ‘ b⟩ₖ ∈ booleanOrder B m c z
      rw [← hB.join_zero (hB.compl_mem hbB)]
      exact (hB.meet_le_iff_le_compl_join hbB hMwx hB.zero_mem).mp
        (by rw [hZero]; exact hB.order_refl hB.zero_mem)
    have hbLeCb := hB.order_trans hbB hNB (hB.compl_mem hbB) hbLeN hNLeCb
    have hbZero : b = z := by
      have h1 := hB.le_meet hbB (hB.compl_mem hbB) hbB (hB.order_refl hbB) hbLeCb
      rw [hB.meet_compl hbB] at h1
      exact hB.order_antisymm hbB hB.zero_mem h1 (hB.zero_le hbB)
    exact hbNeZ hbZero
  -- Pick `y ∈ V^B` of least `vbRank B y` such that `b ∧ ‖y ∈ x‖ ≠ z`.
  let P : V → Prop := fun α ↦
    ∃ w : V, InBooleanUniverse B w ∧ vbRank B w = α ∧ m ‘ ⟨b, vbMemVal B j m c z w x⟩ₖ ≠ z
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI := InBooleanUniverse.definable B
    letI := vbRank.definable B
    letI := vbMemVal.definable B j m c z
    unfold P
    definability
  obtain ⟨w₀, hw₀, hw₀Ne⟩ := hExWitness
  obtain ⟨α, hα, ⟨y, hy, hRankY, hdNeZ⟩, hLeast⟩ :=
    exists_least_ordinal_of_exists P hP ⟨vbRank B w₀, vbRank_isOrdinal B w₀, w₀, hw₀, rfl, hw₀Ne⟩
  let d := m ‘ ⟨b, vbMemVal B j m c z y x⟩ₖ
  have hMyx := vbMemVal_mem hComp hy hx
  have hdB : d ∈ B := hB.meet_mem hbB hMyx
  -- Show `m ‘ ⟨d, A_y⟩ₖ = z`, where `A_y = ⟦∀ z ∈ x, z ∉ y⟧`.
  let φA : Semisentence ℒₛₑₜ 2 := “y x. ∀ z ∈ x, z ∉ y”
  have hyx : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦ Fin.cases hy hx1 i
  have hAyB := vbFormulaVal_mem hComp (ε := Empty.elim) hyx (fun a ↦ Empty.elim a) φA
  have hInstE : ⟨m ‘ ⟨vbMemVal B j m c z y x,
      vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ,
      vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE⟩ₖ ∈ booleanOrder B m c z :=
    vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
      (Semiformula.rel Language.Set.Rel.mem ![#0, #1] ⋏ φA) hy
  have hMeetDA : m ‘ ⟨d, vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ = z := by
    apply hB.order_antisymm (hB.meet_mem hdB hAyB) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hdB hAyB))
    have hAssoc : m ‘ ⟨d, vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ =
        m ‘ ⟨b, m ‘ ⟨vbMemVal B j m c z y x,
          vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ⟩ₖ :=
      hB.meet_assoc hbB hMyx hAyB
    rw [hAssoc]
    have hMono := hB.meet_mono hbB hbB (hB.meet_mem hMyx hAyB) hEB
      (hB.order_refl hbB) hInstE
    rwa [hMeetBE] at hMono
  -- Show some `t ∈ domain y` has `d ∧ (y ‘ t ∧ ‖t ∈ x‖) ≠ z`, contradicting minimality of `α`.
  have hExDom : ∃ t ∈ domain y,
      m ‘ ⟨d, m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ⟩ₖ ≠ z := by
    by_contra hAllZ
    push_neg at hAllZ
    have hdLeA : ⟨d, vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ ∈
        booleanOrder B m c z := by
      have hMeetA := vbFormulaVal_all_isClassMeet hComp (ε := Empty.elim) hyx
        (fun a ↦ Empty.elim a)
        (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
          Semiformula.nrel Language.Set.Rel.mem ![#0, #1])
      apply hMeetA.2.2 d hdB
      intro w hw
      have hMwx := vbMemVal_mem hComp hw hx
      have hMwy := vbMemVal_mem hComp hw hy
      change ⟨d, j ‘ ⟨c ‘ (vbMemVal B j m c z w x), c ‘ (vbMemVal B j m c z w y)⟩ₖ⟩ₖ ∈
        booleanOrder B m c z
      rw [← hB.deMorgan_meet hMwx hMwy]
      have hMeetLe : ⟨m ‘ ⟨vbMemVal B j m c z w x, vbMemVal B j m c z w y⟩ₖ, c ‘ d⟩ₖ ∈
          booleanOrder B m c z := by
        rw [hB.meet_comm hMwx hMwy]
        apply meet_vbMemVal_le_of_domain hComp hw hy hMwx (hB.compl_mem hdB)
        intro t ht
        have htV := inBooleanUniverse_of_mem_domain hy ht
        have hEwt := vbEqVal_mem hComp hw htV
        have hytB := vbVal_mem_carrier hy ht
        have hMtx := vbMemVal_mem hComp htV hx
        have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, y ‘ t⟩ₖ, vbMemVal B j m c z w x⟩ₖ,
            m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
          have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, y ‘ t⟩ₖ, vbMemVal B j m c z w x⟩ₖ =
              m ‘ ⟨y ‘ t, m ‘ ⟨vbMemVal B j m c z w x, vbEqVal B j m c z w t⟩ₖ⟩ₖ := by
            rw [hB.meet_comm hEwt hytB, hB.meet_assoc hytB hEwt hMwx, hB.meet_comm hEwt hMwx]
          rw [hRearr]
          exact hB.meet_mono hytB hytB (hB.meet_mem hMwx hEwt) hMtx
            (hB.order_refl hytB) (vbMemVal_congr_left hComp hw hx htV)
        have hStep2 : ⟨m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ, c ‘ d⟩ₖ ∈
            booleanOrder B m c z := by
          rw [← hB.join_zero (hB.compl_mem hdB)]
          exact (hB.meet_le_iff_le_compl_join hdB (hB.meet_mem hytB hMtx) hB.zero_mem).mp
            (by rw [hAllZ t ht]; exact hB.order_refl hB.zero_mem)
        exact hB.order_trans (hB.meet_mem (hB.meet_mem hEwt hytB) hMwx)
          (hB.meet_mem hytB hMtx) (hB.compl_mem hdB) hStep1 hStep2
      have hCompLe := (hB.compl_le_compl_iff (hB.meet_mem hMwx hMwy) (hB.compl_mem hdB)).mpr hMeetLe
      rwa [hB.compl_involutive hdB] at hCompLe
    have hdZero : d = z := by
      have h1 := hB.le_meet hdB hAyB hdB (hB.order_refl hdB) hdLeA
      rw [hMeetDA] at h1
      exact hB.order_antisymm hdB hB.zero_mem h1 (hB.zero_le hdB)
    exact hdNeZ hdZero
  obtain ⟨t, ht, htNeZ⟩ := hExDom
  have htV := inBooleanUniverse_of_mem_domain hy ht
  have hytB := vbVal_mem_carrier hy ht
  have hMtx := vbMemVal_mem hComp htV hx
  have hbtNeZ : m ‘ ⟨b, vbMemVal B j m c z t x⟩ₖ ≠ z := by
    intro hbtZ
    apply htNeZ
    apply hB.order_antisymm (hB.meet_mem hdB (hB.meet_mem hytB hMtx)) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hdB (hB.meet_mem hytB hMtx)))
    have hLe : ⟨m ‘ ⟨d, m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ⟩ₖ,
        m ‘ ⟨b, vbMemVal B j m c z t x⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      hB.meet_mono hdB hbB (hB.meet_mem hytB hMtx) hMtx
        (hB.meet_le_left hbB hMyx) (hB.meet_le_right hytB hMtx)
    rwa [hbtZ] at hLe
  have hlt : vbRank B t ∈ α := hRankY ▸ vbRank_lt_of_mem_domain hy ht
  have hSub := hLeast (vbRank B t) (vbRank_isOrdinal B t) ⟨t, htV, rfl, hbtNeZ⟩
  exact mem_irrefl (vbRank B t) (hSub (vbRank B t) hlt)

/-! ### Part 8: Zermelo Set Theory (`𝗭`) in `V^B` -/

/-- **Zermelo set theory (`𝗭`) holds in `V^B`** (pure `ZF`, choice-free). -/
theorem vbModels_Z {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o 𝗭 := by
  intro σ hσ
  cases hσ with
  | axiom_of_equality _ hφ => exact vbModels_eqAxiom hComp _ hφ
  | axiom_of_empty_set => exact vbModels_empty hComp
  | axiom_of_extentionality => exact vbModels_extentionality hComp
  | axiom_of_pairing => exact vbModels_pairing hComp
  | axiom_of_union => exact vbModels_union hComp
  | axiom_of_power_set => exact vbModels_power hComp
  | axiom_of_infinity => exact vbModels_infinity hComp
  | axiom_of_foundation => exact vbModels_foundation hComp
  | axiom_of_separation φ => exact vbModels_separationSchema hComp φ

end LO.FirstOrder.SetTheory
