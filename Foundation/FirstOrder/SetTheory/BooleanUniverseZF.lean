module

public import Foundation.FirstOrder.SetTheory.BooleanUniverseZ
public import Foundation.FirstOrder.SetTheory.Collection
import Mathlib.Tactic.FinCases

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Collection, Replacement, and Full `ZF` in the Boolean-Valued Universe `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]`,
choice-free), we prove:
1. **Stage-bounding Collection in `V^B`** (`vbCollection_stage_exists`): for any `A ∈ V^B` and
   formula `ψ(y, x, e, ε)`, Replacement over `domain A ×ˢ B` collects the least stage ordinal
   realizing each attainable Boolean value `b = ⟦ψ(y, u, e, ε)⟧^{V^B}` (`u ∈ domain A`), yielding
   an ordinal `γ` such that `vbStage B γ` already attains every Boolean value `⟦ψ(y, u, e, ε)⟧^{V^B}`
   for every `u ∈ domain A`.
2. **Collection Schema in `V^B`** (`vbModels_collectionSchema`,
   `vbModels_collectionSchemaSyntactic`): taking the constant-`o` name `C = vbConstOne o (vbStage B γ)`
   witnesses Collection with Boolean value `o`.
3. **Replacement Schema and Full `ZF` in `V^B`** (`vbModels_replacementSchema`, `vbModels_ZF`,
   `vb_sound_ZF`, `vb_models_of_models_ZF`): every axiom of `𝗭𝗙` — and hence every theorem of `ZF` —
   evaluates to `o` in `V^B`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Part 1: Definability Helpers and Stage-Bounding Collection in `V^B` -/

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem vb_definable_binary_rel {n : ℕ} {R : (Fin (n + 3) → V) → Prop}
    (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation₃[V] (fun u y b : V ↦ R (b :> y :> u :> e)) := by
  let g : Fin (n + 3) → (Fin 3 → V) → V :=
    (fun w ↦ w 2) :> (fun w ↦ w 1) :> (fun w ↦ w 0) :> fun i _ ↦ e i
  have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact Language.DefinableFunction.projection (2 : Fin 3)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (1 : Fin 3)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection (0 : Fin 3)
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
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem vbCollection_leastStage_definable (B : V) (R3 : V → V → V → Prop)
    (hR3 : ℒₛₑₜ-relation₃[V] R3) :
    ℒₛₑₜ-relation[V] (fun p α : V ↦
      IsOrdinal α ∧
      (∃ y ∈ vbStage B α, R3 (kpair.π₁ p) y (kpair.π₂ p)) ∧
      ∀ β : V, IsOrdinal β → (∃ y ∈ vbStage B β, R3 (kpair.π₁ p) y (kpair.π₂ p)) → α ⊆ β) := by
  letI := hR3
  letI := vbStage.definable B
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem vbCollection_dom_definable (B : V) (R3 : V → V → V → Prop)
    (hR3 : ℒₛₑₜ-relation₃[V] R3) :
    ℒₛₑₜ-predicate[V] (fun p : V ↦
      ∃ y : V, InBooleanUniverse B y ∧ R3 (kpair.π₁ p) y (kpair.π₂ p)) := by
  letI := hR3
  letI := InBooleanUniverse.definable B
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem vbCollection_stageWitness_definable (B u b : V) (R3 : V → V → V → Prop)
    (hR3 : ℒₛₑₜ-relation₃[V] R3) :
    ℒₛₑₜ-predicate[V] (fun α : V ↦ ∃ y ∈ vbStage B α, R3 u y b) := by
  letI := hR3
  letI := vbStage.definable B
  definability

/-- **Stage-bounding Collection in `V^B`** (pure `ZF`): for every `A ∈ V^B` and every formula
`ψ(y, u, e, ε)`, there exists an ordinal `γ` such that for every `u ∈ domain A` and every `y ∈ V^B`,
some `y' ∈ vbStage B γ` attains the exact same Boolean truth value
`⟦ψ(y', u, e, ε)⟧^{V^B} = ⟦ψ(y, u, e, ε)⟧^{V^B}`. -/
theorem vbCollection_stage_exists {B j m c z o A : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hA : InBooleanUniverse B A)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) :
    ∃ γ : V, IsOrdinal γ ∧
      ∀ u ∈ domain A, ∀ y : V, InBooleanUniverse B y →
        ∃ y' ∈ vbStage B γ,
          vbFormulaVal B j m c z o (y' :> u :> e) ε ψ =
            vbFormulaVal B j m c z o (y :> u :> e) ε ψ := by
  obtain ⟨R, hR, hRSpec⟩ := (vbFormulaVal_mem_and_definable hComp ε hε ψ).2
  let R3 : V → V → V → Prop := fun u y b ↦ R (b :> y :> u :> e)
  have hR3 : ℒₛₑₜ-relation₃[V] R3 := vb_definable_binary_rel e hR
  let D : V := sep (domain A ×ˢ B)
    (fun p : V ↦ ∃ y : V, InBooleanUniverse B y ∧ R3 (kpair.π₁ p) y (kpair.π₂ p))
    (vbCollection_dom_definable B R3 hR3)
  let L : V → V → Prop := fun p α ↦
    IsOrdinal α ∧
    (∃ y ∈ vbStage B α, R3 (kpair.π₁ p) y (kpair.π₂ p)) ∧
    ∀ β : V, IsOrdinal β → (∃ y ∈ vbStage B β, R3 (kpair.π₁ p) y (kpair.π₂ p)) → α ⊆ β
  have hL : ℒₛₑₜ-relation[V] L := vbCollection_leastStage_definable B R3 hR3
  have hUnique : ∀ p ∈ D, ∃! α : V, L p α := by
    intro p hp
    obtain ⟨_, y, hyVB, hyR⟩ := mem_sep_iff.mp hp
    obtain ⟨β₀, hβ₀, hyβ₀⟩ := hyVB
    obtain ⟨α, hα, hWit, hLeast⟩ := exists_least_ordinal_of_exists
      (fun α ↦ ∃ y ∈ vbStage B α, R3 (kpair.π₁ p) y (kpair.π₂ p))
      (vbCollection_stageWitness_definable B (kpair.π₁ p) (kpair.π₂ p) R3 hR3)
      ⟨β₀, hβ₀, y, hyβ₀, hyR⟩
    refine ⟨α, ⟨hα, hWit, hLeast⟩, ?_⟩
    intro α' hα'
    exact subset_antisymm (hα'.2.2 α hα hWit) (hLeast α' hα'.1 hα'.2.1)
  obtain ⟨Ω, hΩ⟩ := replacement_exists_on D L hL hUnique
  have hγ : IsOrdinal (⋃ˢ Ω) := IsOrdinal.sUnion (fun α hα ↦ by
    obtain ⟨p, _, hpα⟩ := (hΩ α).mp hα
    exact hpα.1)
  refine ⟨⋃ˢ Ω, hγ, ?_⟩
  intro u hu y hy
  have huV := inBooleanUniverse_of_mem_domain hA hu
  let b := vbFormulaVal B j m c z o (y :> u :> e) ε ψ
  have hbB : b ∈ B := vbFormulaVal_mem hComp (e := y :> u :> e)
    (fun i ↦ Fin.cases hy (fun j ↦ Fin.cases huV he j) i) hε ψ
  have hRyb : R3 u y b :=
    (hRSpec (y :> u :> e) (fun i ↦ Fin.cases hy (fun j ↦ Fin.cases huV he j) i) b).mpr rfl
  have hpD : ⟨u, b⟩ₖ ∈ D := by
    refine mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hu, hbB⟩, y, hy, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRyb
  obtain ⟨α, hαL, _⟩ := hUnique ⟨u, b⟩ₖ hpD
  have hαΩ : α ∈ Ω := (hΩ α).mpr ⟨⟨u, b⟩ₖ, hpD, hαL⟩
  obtain ⟨y', hy'α, hy'R⟩ := hαL.2.1
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hy'R
  have hy'γ : y' ∈ vbStage B (⋃ˢ Ω) :=
    vbStage_mono B hαL.1 hγ (subset_sUnion_of_mem hαΩ) y' hy'α
  have hy'V : InBooleanUniverse B y' := mem_vbStage_inBooleanUniverse hγ hy'γ
  have hEq : b = vbFormulaVal B j m c z o (y' :> u :> e) ε ψ :=
    (hRSpec (y' :> u :> e) (fun i ↦ Fin.cases hy'V (fun j ↦ Fin.cases huV he j) i) b).mp hy'R
  exact ⟨y', hy'γ, hEq.symm⟩

/-! ### Part 2: Collection Schemata in `V^B` -/

/-- Multi-parameter syntactic Collection schema matching `Axiom.replacementSchema`. -/
def Axiom.collectionSchemaSyntactic (φ : SyntacticSemiformula ℒₛₑₜ 2) : Sentence ℒₛₑₜ :=
  .univCl “∀ A, ∃ C, ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ C, !φ x y”

/-- **Syntactic Collection Schema in `V^B`** (pure `ZF`). -/
theorem vbModels_collectionSchemaSyntactic {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    VBModelsSentence B j m c z o (Axiom.collectionSchemaSyntactic φ) := by
  have hB := hComp.1
  unfold VBModelsSentence Axiom.collectionSchemaSyntactic
  rw [vbFormulaVal_univCl_eq_one_iff hComp]
  intro ε hε
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) hε]
  intro A hA
  have hA1 : ∀ i : Fin 1, InBooleanUniverse B ((A :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hA
  let ψ : SyntacticSemiformula ℒₛₑₜ 2 := φ ⇜ ![#1, #0]
  obtain ⟨γ, hγ, hStage⟩ := vbCollection_stage_exists hComp hA (e := ![])
    (fun i ↦ Fin.elim0 i) hε ψ
  let C : V := vbConstOne o (vbStage B γ)
  have hD : ∀ w ∈ vbStage B γ, InBooleanUniverse B w :=
    fun _ hw ↦ mem_vbStage_inBooleanUniverse hγ hw
  have hCV : InBooleanUniverse B C := vbConstOne_inBooleanUniverse hB hD
  have hInst := vbFormulaVal_inst_le_exs hComp hA1 hε
    (“C A. ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ C, !φ x y” : SyntacticSemiformula ℒₛₑₜ 2) hCV
  have hBody : vbFormulaVal B j m c z o (C :> A :> ![]) ε
      (“C A. ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ C, !φ x y” : SyntacticSemiformula ℒₛₑₜ 2) = o := by
    have hCA : ∀ i : Fin 2, InBooleanUniverse B ((C :> A :> ![]) i) := fun i ↦ Fin.cases hCV hA1 i
    let inner : SyntacticSemiformula ℒₛₑₜ 3 :=
      “x C A. (∃ y, !φ x y) → ∃ y ∈ C, !φ x y”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp hCA hε #1 inner
    simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o (C :> A :> ![]) ε (membershipBall #1 inner) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro u hu
    have huV := inBooleanUniverse_of_mem_domain hA hu
    have huCA : ∀ i : Fin 3, InBooleanUniverse B ((u :> C :> A :> ![]) i) :=
      fun i ↦ Fin.cases huV hCA i
    have hInnerOne : vbFormulaVal B j m c z o (u :> C :> A :> ![]) ε inner = o := by
      rw [vbFormulaVal_imp_eq_one_iff hComp huCA hε]
      let φEx : SyntacticSemiformula ℒₛₑₜ 4 := “y x C A. !φ x y”
      have hJoinAll := vbFormulaVal_exs_isClassJoin hComp huCA hε φEx
      have hJoinC := vbFormulaVal_membershipBex_isFamilyJoin hComp huCA hε #1 φEx
      simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hJoinC
      change ⟨vbFormulaVal B j m c z o (u :> C :> A :> ![]) ε (∃⁰ φEx),
        vbFormulaVal B j m c z o (u :> C :> A :> ![]) ε (membershipBex #1 φEx)⟩ₖ ∈
        booleanOrder B m c z
      apply hJoinAll.2.2 _ hJoinC.1
      intro y hy
      obtain ⟨y', hy'γ, hEqψ⟩ := hStage u hu y hy
      have hEvalEq (w : V) :
          vbFormulaVal B j m c z o (w :> u :> C :> A :> ![]) ε φEx =
            vbFormulaVal B j m c z o (w :> u :> ![]) ε ψ := by
        change vbFormulaVal B j m c z o (w :> u :> C :> A :> ![]) ε (φ ⇜ ![#1, #0]) =
          vbFormulaVal B j m c z o (w :> u :> ![]) ε (φ ⇜ ![#1, #0])
        rw [vbFormulaVal_substs, vbFormulaVal_substs]
        congr 1
        funext i; fin_cases i <;> simp
      have hy'Dom : y' ∈ domain C := by
        simpa only [C, domain_vbConstOne] using hy'γ
      have hInstC := hJoinC.2.1 y' hy'Dom
      dsimp only at hInstC
      have hCy' : C ‘ y' = o := vbConstOne_apply hy'γ
      have hValB : vbFormulaVal B j m c z o (y' :> u :> C :> A :> ![]) ε φEx ∈ B :=
        vbFormulaVal_mem hComp (e := y' :> u :> C :> A :> ![])
          (fun i ↦ Fin.cases (hD y' hy'γ) huCA i) hε φEx
      rw [hCy', hB.meet_comm hB.one_mem hValB, hB.meet_one hValB] at hInstC
      dsimp only
      rw [hEvalEq y, ← hEqψ, ← hEvalEq y']
      exact hInstC
    dsimp only
    rw [hInnerOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hA hu))]
    exact hB.order_refl hB.one_mem
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le (vbFormulaVal_mem hComp hA1 hε _) hInst

/-- **Single-parameter Collection Schema (`Axiom.collectionSchema`) in `V^B`** (pure `ZF`). -/
theorem vbModels_collectionSchema {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : Semisentence ℒₛₑₜ 3) :
    VBModelsSentence B j m c z o (Axiom.collectionSchema φ) := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.collectionSchema
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro p hp
  have hp1 : ∀ i : Fin 1, InBooleanUniverse B ((p :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hp
  rw [vbFormulaVal_all_eq_one_iff hComp hp1 (fun a ↦ Empty.elim a)]
  intro A hA
  have hAp : ∀ i : Fin 2, InBooleanUniverse B ((A :> p :> ![]) i) := fun i ↦ Fin.cases hA hp1 i
  let ψ : Semisentence ℒₛₑₜ 3 := φ ⇜ ![#1, #0, #2]
  obtain ⟨γ, hγ, hStage⟩ := vbCollection_stage_exists hComp hA (e := ![p]) (ε := Empty.elim)
    (fun i ↦ by fin_cases i; exact hp) (fun a ↦ Empty.elim a) ψ
  let C : V := vbConstOne o (vbStage B γ)
  have hD : ∀ w ∈ vbStage B γ, InBooleanUniverse B w :=
    fun _ hw ↦ mem_vbStage_inBooleanUniverse hγ hw
  have hCV : InBooleanUniverse B C := vbConstOne_inBooleanUniverse hB hD
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hAp (fun a ↦ Empty.elim a)
    (“C A p. ∀ x ∈ A, (∃ y, !φ x y p) → ∃ y ∈ C, !φ x y p” : Semisentence ℒₛₑₜ 3) hCV
  have hBody : vbFormulaVal B j m c z o (C :> A :> p :> ![]) Empty.elim
      (“C A p. ∀ x ∈ A, (∃ y, !φ x y p) → ∃ y ∈ C, !φ x y p” : Semisentence ℒₛₑₜ 3) = o := by
    have hCAp : ∀ i : Fin 3, InBooleanUniverse B ((C :> A :> p :> ![]) i) :=
      fun i ↦ Fin.cases hCV hAp i
    let inner : Semisentence ℒₛₑₜ 4 :=
      “x C A p. (∃ y, !φ x y p) → ∃ y ∈ C, !φ x y p”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) hCAp
      (fun a ↦ Empty.elim a) #1 inner
    simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o (C :> A :> p :> ![]) Empty.elim (membershipBall #1 inner) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro u hu
    have huV := inBooleanUniverse_of_mem_domain hA hu
    have huCAp : ∀ i : Fin 4, InBooleanUniverse B ((u :> C :> A :> p :> ![]) i) :=
      fun i ↦ Fin.cases huV hCAp i
    have hInnerOne : vbFormulaVal B j m c z o (u :> C :> A :> p :> ![]) Empty.elim inner = o := by
      rw [vbFormulaVal_imp_eq_one_iff hComp huCAp (fun a ↦ Empty.elim a)]
      let φEx : Semisentence ℒₛₑₜ 5 := “y x C A p. !φ x y p”
      have hJoinAll := vbFormulaVal_exs_isClassJoin hComp (ε := Empty.elim) huCAp
        (fun a ↦ Empty.elim a) φEx
      have hJoinC := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) huCAp
        (fun a ↦ Empty.elim a) #1 φEx
      simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hJoinC
      change ⟨vbFormulaVal B j m c z o (u :> C :> A :> p :> ![]) Empty.elim (∃⁰ φEx),
        vbFormulaVal B j m c z o (u :> C :> A :> p :> ![]) Empty.elim (membershipBex #1 φEx)⟩ₖ ∈
        booleanOrder B m c z
      apply hJoinAll.2.2 _ hJoinC.1
      intro y hy
      obtain ⟨y', hy'γ, hEqψ⟩ := hStage u hu y hy
      have hEvalEq (w : V) :
          vbFormulaVal B j m c z o (w :> u :> C :> A :> p :> ![]) Empty.elim φEx =
            vbFormulaVal B j m c z o (w :> u :> ![p]) Empty.elim ψ := by
        change vbFormulaVal B j m c z o (w :> u :> C :> A :> p :> ![]) Empty.elim
            (φ ⇜ ![#1, #0, #4]) =
          vbFormulaVal B j m c z o (w :> u :> ![p]) Empty.elim (φ ⇜ ![#1, #0, #2])
        rw [vbFormulaVal_substs, vbFormulaVal_substs]
        congr 1
        funext i; fin_cases i <;> simp
      have hy'Dom : y' ∈ domain C := by
        simpa only [C, domain_vbConstOne] using hy'γ
      have hInstC := hJoinC.2.1 y' hy'Dom
      dsimp only at hInstC
      have hCy' : C ‘ y' = o := vbConstOne_apply hy'γ
      have hValB : vbFormulaVal B j m c z o (y' :> u :> C :> A :> p :> ![]) Empty.elim φEx ∈ B :=
        vbFormulaVal_mem hComp (ε := Empty.elim) (e := y' :> u :> C :> A :> p :> ![])
          (fun i ↦ Fin.cases (hD y' hy'γ) huCAp i) (fun a ↦ Empty.elim a) φEx
      rw [hCy', hB.meet_comm hB.one_mem hValB, hB.meet_one hValB] at hInstC
      dsimp only
      rw [hEvalEq y, ← hEqψ, ← hEvalEq y']
      exact hInstC
    dsimp only
    rw [hInnerOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hA hu))]
    exact hB.order_refl hB.one_mem
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hAp (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 3: Replacement Schema and Full `ZF` in `V^B` -/

/-- **Axiom Schema of Replacement in `V^B`** (pure `ZF`): deduced from `𝗭` + Collection via
first-order transfer (`vb_models_of_models`). -/
theorem vbModels_replacementSchema {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    VBModelsSentence B j m c z o (Axiom.replacementSchema φ) := by
  let T : SetTheory := 𝗭 + {Axiom.collectionSchemaSyntactic φ}
  haveI : 𝗘𝗤 ⪯ T :=
    Entailment.WeakerThan.trans (inferInstanceAs ((𝗘𝗤 : Theory ℒₛₑₜ) ⪯ 𝗭))
      (inferInstanceAs (𝗭 ⪯ T))
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add (vbModels_Z hComp)
      (vbModelsTheory_singleton (vbModels_collectionSchemaSyntactic hComp φ))
  apply vb_models_of_models hComp T hT (Axiom.replacementSchema φ)
  intro M _ _ hM
  haveI : M ⊧ₘ* 𝗭 := ModelsTheory.of_add_left M 𝗭 {Axiom.collectionSchemaSyntactic φ}
  have hCollM : M ⊧ₘ Axiom.collectionSchemaSyntactic φ :=
    ModelsTheory.models M (show Axiom.collectionSchemaSyntactic φ ∈ T from
      Or.inr (Set.mem_singleton _))
  have hColl : ∀ f : ℕ → M, ∀ X : M, ∃ C : M,
      ∀ x ∈ X, (∃ y : M, Semiformula.Evalm M ![x, y] f φ) →
        ∃ y ∈ C, Semiformula.Evalm M ![x, y] f φ := by
    have hRaw : ∀ f : ℕ → M, ∀ X : M, ∃ C : M,
        ∀ x ∈ X, ∀ y : M, Semiformula.Evalm M ![x, y] f φ →
          ∃ y' ∈ C, Semiformula.Evalm M ![x, y'] f φ := by
      simpa [models_iff, Axiom.collectionSchemaSyntactic, Semiformula.eval_univCl,
        Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using hCollM
    intro f X
    obtain ⟨C, hC⟩ := hRaw f X
    exact ⟨C, fun x hx ⟨y, hy⟩ ↦ hC x hx y hy⟩
  suffices H : ∀ f : ℕ → M,
      (∀ x : M, ∃! y : M, Semiformula.Evalm M ![x, y] f φ) →
        ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x ∈ X, Semiformula.Evalm M ![x, y] f φ by
    simpa [models_iff, Axiom.replacementSchema, Semiformula.eval_univCl,
      Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using H
  intro f hFun X
  obtain ⟨C, hC⟩ := hColl f X
  let R : M → M → Prop := fun x y ↦ Semiformula.Evalm M ![x, y] f φ
  have hR : ℒₛₑₜ-relation[M] R := by
    refine ⟨Rew.rewriteMap f ▹ φ, fun v ↦ ?_⟩
    have hv : ![v 0, v 1] = v := Matrix.fun_eq_vec_two.symm
    change Semiformula.Evalm M v id (Rew.rewriteMap f ▹ φ) ↔ Semiformula.Evalm M ![v 0, v 1] f φ
    rw [Semiformula.eval_rewriteMap, hv]
    rfl
  letI := hR
  let Y : M := {y ∈ C ; ∃ x ∈ X, R x y}
  refine ⟨Y, fun y ↦ ?_⟩
  simp only [Y, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨x, hxX, hRxy⟩
    refine ⟨?_, x, hxX, hRxy⟩
    obtain ⟨y', hy'C, hRxy'⟩ := hC x hxX ⟨y, hRxy⟩
    have hyEq : y = y' := (hFun x).unique hRxy hRxy'
    rwa [hyEq]

/-- **Zermelo-Fraenkel Set Theory (`𝗭𝗙`) holds in `V^B`** (pure `ZF`, choice-free). -/
theorem vbModels_ZF {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o 𝗭𝗙 := by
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
  | axiom_of_replacement φ => exact vbModels_replacementSchema hComp φ

/-- Every sentence provable in `ZF` evaluates to `o` in `V^B`. -/
theorem vb_sound_ZF {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {σ : Sentence ℒₛₑₜ} (hd : 𝗭𝗙 ⊢ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_sound! hComp (vbModels_ZF hComp) hd

/-- Every sentence holding in all `SetStructure` models of `ZF` evaluates to `o` in `V^B`. -/
theorem vb_models_of_models_ZF {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (σ : Sentence ℒₛₑₜ)
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭𝗙], M ⊧ₘ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_models_of_models hComp 𝗭𝗙 (vbModels_ZF hComp) σ H

end LO.FirstOrder.SetTheory
