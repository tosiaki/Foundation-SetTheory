module

public import Foundation.FirstOrder.SetTheory.BooleanUniverseFullness

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### First-Order Soundness, Equality Axioms, Transfer, and Name Builders for `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]`,
choice-free), we lift the set-domain Boolean-valued logic soundness of `BooleanValuedLogic` to the
proper class `V^B` (`InBooleanUniverse B`):
1. **Rewriting, free-variable congruence, and universal closure** (`vbFormulaVal_shift`,
   `vbFormulaVal_free_zero`, `vbFormulaVal_congr_fvars`, `vbFormulaVal_allClosure_eq_one_iff`,
   `vbFormulaVal_univCl_eq_one_iff`).
2. **Sequent soundness and equality axioms on `V^B`** (`vb_derivation_sound`, `vb_sound`,
   `vb_sound!`, `vbModels_eqAxiom`).
3. **First-order semantic transfer to `V^B`** (`vb_models_of_models`,
   `vb_le_of_models_allClosure_imp`, `vb_eq_of_models_allClosure_iff`): if `T` is a set theory
   extending `𝗘𝗤` that evaluates to `o` in `V^B`, then every sentence (or universally closed
   implication/biconditional) valid in all `SetStructure` models of `T` evaluates to `o` in `V^B`.
4. **General `V^B` name constructors** (`inBooleanUniverse_of_function_to_carrier`,
   `vbConstOne o D := D ×ˢ {o}`) with exact membership join and bounded quantifier laws. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Part 1: Rewriting, Free-Variable Congruence, and Universal Closure in `V^B` -/

section RewritingAndClosure
variable {B j m c z o : V}

theorem vbFormulaVal_shift {n : ℕ} (e : Fin n → V) (ε : ℕ → V) (a : V)
    (φ : SyntacticSemiformula ℒₛₑₜ n) :
    vbFormulaVal B j m c z o e (a :>ₙ ε) (Rewriting.shift φ) =
    vbFormulaVal B j m c z o e ε φ := by
  rw [vbFormulaVal_rew]
  congr 1

theorem vbFormulaVal_free_zero (ε : ℕ → V) (a : V) (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    vbFormulaVal B j m c z o ![] (a :>ₙ ε) (Rewriting.free φ) =
    vbFormulaVal B j m c z o ![a] ε φ := by
  rw [vbFormulaVal_rew]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [Function.comp_def]
  | succ j => exact Fin.elim0 j

theorem vbFormulaVal_congr_fvars {ξ : Type*} [DecidableEq ξ] {n : ℕ}
    {e : Fin n → V} {ε₁ ε₂ : ξ → V}
    (φ : Semiformula ℒₛₑₜ ξ n) (hEq : ∀ a, φ.FVar? a → ε₁ a = ε₂ a) :
    vbFormulaVal B j m c z o e ε₁ φ = vbFormulaVal B j m c z o e ε₂ φ := by
  match φ with
  | ⊤ => rfl
  | ⊥ => rfl
  | .rel r v =>
    cases r with
    | eq =>
      have hv (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_rel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_rel_eq, hv 0, hv 1]
    | mem =>
      have hv (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_rel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_rel_mem, hv 0, hv 1]
  | .nrel r v =>
    cases r with
    | eq =>
      have hv (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_nrel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_nrel_eq, hv 0, hv 1]
    | mem =>
      have hv (i : Fin 2) : (v i).valm V e ε₁ = (v i).valm V e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_nrel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_nrel_mem, hv 0, hv 1]
  | φ ⋏ ψ =>
    simp only [vbFormulaVal_and,
      vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simp [ha])),
      vbFormulaVal_congr_fvars ψ (fun a ha ↦ hEq a (by simp [ha]))]
  | φ ⋎ ψ =>
    simp only [vbFormulaVal_or,
      vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simp [ha])),
      vbFormulaVal_congr_fvars ψ (fun a ha ↦ hEq a (by simp [ha]))]
  | ∀⁰ φ =>
    simp only [vbFormulaVal_all]
    congr 1
    funext x
    exact vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simpa using ha))
  | ∃⁰ φ =>
    simp only [vbFormulaVal_exs]
    congr 1
    funext x
    exact vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simpa using ha))

/-- Universal closure `∀⁰* φ` evaluates to `o` in `V^B` iff every `V^B`-tuple makes `φ` evaluate
to `o`. -/
theorem vbFormulaVal_allClosure_eq_one_iff
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {k : ℕ} {e : Fin 0 → V} {ε : ξ → V}
    (hε : ∀ a, InBooleanUniverse B (ε a)) (φ : Semiformula ℒₛₑₜ ξ k) :
    vbFormulaVal B j m c z o e ε (∀⁰* φ) = o ↔
      ∀ e' : Fin k → V, (∀ i, InBooleanUniverse B (e' i)) →
        vbFormulaVal B j m c z o e' ε φ = o := by
  induction k with
  | zero =>
    have he : e = ![] := Matrix.empty_eq e
    subst he
    constructor
    · intro h0 e' _
      have he' : e' = ![] := Matrix.empty_eq e'
      rwa [he']
    · intro hAll
      exact hAll ![] (fun i ↦ Fin.elim0 i)
  | succ k ih =>
    rw [allClosure_succ, ih (∀⁰ φ)]
    constructor
    · intro hAll e' he'
      have hStep := (vbFormulaVal_all_eq_one_iff hComp (fun i ↦ he' i.succ) hε φ).mp
        (hAll (fun i ↦ e' i.succ) (fun i ↦ he' i.succ)) (e' 0) (he' 0)
      have hCons : (e' 0 :> fun i ↦ e' i.succ) = e' := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [hCons] at hStep
    · intro hAll e' he'
      refine (vbFormulaVal_all_eq_one_iff hComp he' hε φ).mpr fun x hx ↦ ?_
      exact hAll (x :> e') (fun i ↦ Fin.cases hx he' i)

/-- Universal closure `φ.univCl` of a syntactic formula evaluates to `o` in `V^B` iff every
`V^B`-assignment to its free variables makes `φ` evaluate to `o`. -/
theorem vbFormulaVal_univCl_eq_one_iff
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (φ : SyntacticFormula ℒₛₑₜ) :
    vbFormulaValSentence B j m c z o φ.univCl = o ↔
      ∀ ε : ℕ → V, (∀ k, InBooleanUniverse B (ε k)) →
        vbFormulaVal B j m c z o ![] ε φ = o := by
  have hEmpty : ∀ _ : ℕ, InBooleanUniverse B (∅ : V) := fun _ ↦ empty_inBooleanUniverse B
  have hEmb : vbFormulaValSentence B j m c z o φ.univCl =
      vbFormulaVal B j m c z o ![] (fun _ ↦ ∅) φ.univCl' := by
    unfold vbFormulaValSentence
    rw [← vbFormulaVal_emb (ξ' := ℕ) ![] (fun _ ↦ ∅) φ.univCl]
    simp only [Semiformula.coe_univCl_eq_univCl']
  rw [hEmb, Semiformula.univCl', vbFormulaVal_allClosure_eq_one_iff hComp hEmpty]
  constructor
  · intro hAll ε hε
    have hInst := hAll (fun i : Fin (0 + φ.fvSup) ↦ ε i.val) (fun i ↦ hε i.val)
    rw [vbFormulaVal_rew] at hInst
    have hEmpty0 : (Semiterm.valm V (fun i : Fin (0 + φ.fvSup) ↦ ε i.val) (fun _ ↦ ∅) ∘
        ⇑(@Rew.fixitr ℒₛₑₜ 0 φ.fvSup) ∘ Semiterm.bvar) = ![] := Matrix.empty_eq _
    rw [hEmpty0] at hInst
    rw [← vbFormulaVal_congr_fvars φ (e := ![])
      (ε₁ := Semiterm.valm V (fun i : Fin (0 + φ.fvSup) ↦ ε i.val) (fun _ ↦ ∅) ∘
        ⇑(@Rew.fixitr ℒₛₑₜ 0 φ.fvSup) ∘ Semiterm.fvar) (ε₂ := ε)]
    · exact hInst
    · intro k hk
      have hlt : k < φ.fvSup := Semiformula.lt_fvSup_of_fvar? hk
      simp [Function.comp_def, Rew.fixitr_fvar, hlt]
  · intro hAll e' he'
    rw [vbFormulaVal_rew]
    have hEmpty0 : (Semiterm.valm V e' (fun _ ↦ ∅) ∘
        ⇑(@Rew.fixitr ℒₛₑₜ 0 φ.fvSup) ∘ Semiterm.bvar) = ![] := Matrix.empty_eq _
    rw [hEmpty0]
    let ε : ℕ → V := fun k ↦ if hk : k < φ.fvSup then e' ⟨k, by omega⟩ else ∅
    have hε : ∀ k, InBooleanUniverse B (ε k) := fun k ↦ by
      dsimp only [ε]
      split_ifs with hk
      · exact he' ⟨k, by omega⟩
      · exact empty_inBooleanUniverse B
    rw [vbFormulaVal_congr_fvars φ (e := ![]) (ε₂ := ε)]
    · exact hAll ε hε
    · intro k hk
      have hlt : k < φ.fvSup := Semiformula.lt_fvSup_of_fvar? hk
      simp [ε, Function.comp_def, Rew.fixitr_fvar, hlt]

end RewritingAndClosure

/-! ### Part 2: Sequent Soundness and Equality Axioms on `V^B` -/

/-- Boolean truth value of a one-sided sequent `Γ` in `V^B` (finite join of its formulas). -/
noncomputable def vbFormulaValSequent (B j m c z o : V)
    (ε : ℕ → V) : Sequent ℒₛₑₜ → V
  | [] => z
  | φ :: Γ => j ‘ ⟨vbFormulaVal B j m c z o ![] ε φ,
                   vbFormulaValSequent B j m c z o ε Γ⟩ₖ

@[simp] theorem vbFormulaValSequent_nil {B j m c z o : V} (ε : ℕ → V) :
    vbFormulaValSequent B j m c z o ε [] = z := rfl

@[simp] theorem vbFormulaValSequent_cons {B j m c z o : V} (ε : ℕ → V)
    (φ : SyntacticFormula ℒₛₑₜ) (Γ : Sequent ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o ε (φ :: Γ) =
      j ‘ ⟨vbFormulaVal B j m c z o ![] ε φ,
           vbFormulaValSequent B j m c z o ε Γ⟩ₖ := rfl

theorem vbFormulaValSequent_shifts {B j m c z o : V}
    (ε : ℕ → V) (a : V) (Γ : Sequent ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o (a :>ₙ ε) (Γ⁺) =
      vbFormulaValSequent B j m c z o ε Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih =>
    change vbFormulaValSequent B j m c z o (a :>ₙ ε) (Rewriting.shift φ :: Γ⁺) = _
    simp only [vbFormulaValSequent_cons, vbFormulaVal_shift, ih]

theorem vbFormulaValSequent_mem {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k)) (Γ : Sequent ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o ε Γ ∈ B := by
  have hB := hComp.1
  induction Γ with
  | nil => exact hB.zero_mem
  | cons φ Γ ih =>
    exact hB.join_mem (vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ) ih

theorem vbFormulaVal_le_sequent {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k))
    {φ : SyntacticFormula ℒₛₑₜ} {Γ : Sequent ℒₛₑₜ} (hMem : φ ∈ Γ) :
    ⟨vbFormulaVal B j m c z o ![] ε φ,
     vbFormulaValSequent B j m c z o ε Γ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  induction Γ with
  | nil => cases hMem
  | cons ψ Γ ih =>
    have hψB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    rcases List.mem_cons.mp hMem with rfl | hIn
    · exact hB.le_join_left hψB hΓB
    · exact hB.order_trans (vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ) hΓB
        (hB.join_mem hψB hΓB) (ih hIn) (hB.le_join_right hψB hΓB)

theorem vbFormulaValSequent_mono {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k))
    {Δ Γ : Sequent ℒₛₑₜ} (hSub : Δ ⊆ Γ) :
    ⟨vbFormulaValSequent B j m c z o ε Δ,
     vbFormulaValSequent B j m c z o ε Γ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hΓB := vbFormulaValSequent_mem hComp hε Γ
  induction Δ with
  | nil => exact hB.zero_le hΓB
  | cons φ Δ ih =>
    have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hΔB := vbFormulaValSequent_mem hComp hε Δ
    exact hB.join_le hφB hΔB hΓB
      (vbFormulaVal_le_sequent hComp hε (hSub (List.mem_cons_self ..)))
      (ih (fun ψ hψ ↦ hSub (List.mem_cons_of_mem φ hψ)))

theorem vbFormulaValSequent_singleton {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k)) (φ : SyntacticFormula ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o ε [φ] =
      vbFormulaVal B j m c z o ![] ε φ :=
  hComp.1.join_zero (vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ)

/-- **First-Order Sequent Soundness in `V^B`** (pure `ZF`): if every sentence in `T` evaluates to
`o` in `V^B`, then every sequent derivable from `T` evaluates to `o` under every `V^B`-assignment
`ε : ℕ → V^B`. -/
theorem vb_derivation_sound {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {Γ : Sequent ℒₛₑₜ} :
    (T : Schema ℒₛₑₜ) ⟹ Γ →
      ∀ (ε : ℕ → V), (∀ k, InBooleanUniverse B (ε k)) →
        vbFormulaValSequent B j m c z o ε Γ = o
  | .axm (φ := φ) hφ => fun ε hε ↦ by
    rcases hφ with ⟨σ, hσT, rfl⟩
    rw [vbFormulaValSequent_singleton hComp hε, vbFormulaVal_emb]
    exact hT σ hσT
  | .axL r v => fun ε hε ↦ by
    have hB := hComp.1
    simp only [vbFormulaValSequent_cons, vbFormulaValSequent_nil]
    have hRelB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    have hNeg : vbFormulaVal B j m c z o ![] ε (.nrel r v) =
        c ‘ (vbFormulaVal B j m c z o ![] ε (.rel r v)) :=
      vbFormulaVal_neg hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    rw [hNeg, hB.join_zero (hB.compl_mem hRelB), hB.join_compl hRelB]
  | .verum => fun _ _ ↦ hComp.1.join_zero hComp.1.one_mem
  | .or (Γ := Γ) (φ := φ) (ψ := ψ) d => fun ε hε ↦ by
    have hB := hComp.1
    have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hψB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    simp only [vbFormulaValSequent_cons, vbFormulaVal_or]
    rw [hB.join_assoc hφB hψB hΓB]
    exact vb_derivation_sound hComp hT d ε hε
  | .and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq => fun ε hε ↦ by
    have hB := hComp.1
    have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hψB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hdp := vb_derivation_sound hComp hT dp ε hε
    have hdq := vb_derivation_sound hComp hT dq ε hε
    simp only [vbFormulaValSequent_cons] at hdp hdq ⊢
    rw [vbFormulaVal_and, hB.join_comm (hB.meet_mem hφB hψB) hΓB, hB.join_distrib hΓB hφB hψB,
      hB.join_comm hΓB hφB, hB.join_comm hΓB hψB, hdp, hdq, hB.meet_self hB.one_mem]
  | .all (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    have hB := hComp.1
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hMeet := vbFormulaVal_all_isClassMeet hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hLow : ∀ a, InBooleanUniverse B a →
        ⟨c ‘ (vbFormulaValSequent B j m c z o ε Γ),
         vbFormulaVal B j m c z o ![a] ε φ⟩ₖ ∈ booleanOrder B m c z := by
      intro a ha
      have hInst := vb_derivation_sound hComp hT d (a :>ₙ ε)
        (fun k ↦ match k with | 0 => ha | k + 1 => hε k)
      simp only [vbFormulaValSequent_cons, vbFormulaVal_free_zero,
        vbFormulaValSequent_shifts] at hInst
      have hφaB := vbFormulaVal_mem hComp (e := ![a]) (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact ha) hε φ
      rw [hB.join_comm hφaB hΓB] at hInst
      exact (hB.compl_le_iff_join_eq_one hΓB hφaB).mpr hInst
    have hLe : ⟨c ‘ (vbFormulaValSequent B j m c z o ε Γ),
        vbFormulaVal B j m c z o ![] ε (∀⁰ φ)⟩ₖ ∈ booleanOrder B m c z := by
      apply hMeet.2.2 _ (hB.compl_mem hΓB)
      intro a ha
      have hCons : (a :> (![] : Fin 0 → V)) = ![a] := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rfl
      dsimp only
      rw [hCons]
      exact hLow a ha
    have hJoinOne := (hB.compl_le_iff_join_eq_one hΓB hMeet.1).mp hLe
    simp only [vbFormulaValSequent_cons]
    rw [hB.join_comm hMeet.1 hΓB]
    exact hJoinOne
  | .exs (Γ := Γ) (φ := φ) t d => fun ε hε ↦ by
    have hB := hComp.1
    have htVB : InBooleanUniverse B (t.valm V ![] ε) := by
      cases t with
      | bvar i => exact Fin.elim0 i
      | fvar k => exact hε k
      | func f _ => exact Empty.elim f
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hJoin := vbFormulaVal_exs_isClassJoin hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have htLe : ⟨vbFormulaVal B j m c z o ![] ε (φ/[t]),
        vbFormulaVal B j m c z o ![] ε (∃⁰ φ)⟩ₖ ∈ booleanOrder B m c z := by
      rw [vbFormulaVal_subst_single]
      have hCons : (t.valm V ![] ε :> (![] : Fin 0 → V)) = ![t.valm V ![] ε] := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rfl
      rw [← hCons]
      exact hJoin.2.1 _ htVB
    have hInst := vb_derivation_sound hComp hT d ε hε
    simp only [vbFormulaValSequent_cons] at hInst ⊢
    have hLe := hB.join_mono (vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε (φ/[t]))
      hJoin.1 hΓB hΓB htLe (hB.order_refl hΓB)
    rw [hInst] at hLe
    exact hB.eq_one_of_one_le (hB.join_mem hJoin.1 hΓB) hLe
  | .wk (Δ := Δ) (Γ := Γ) d hSub => fun ε hε ↦ by
    have hB := hComp.1
    have hLe := vbFormulaValSequent_mono hComp hε hSub
    rw [vb_derivation_sound hComp hT d ε hε] at hLe
    exact hB.eq_one_of_one_le (vbFormulaValSequent_mem hComp hε Γ) hLe
  | .cut (Γ := Γ) (φ := φ) dp dn => fun ε hε ↦ by
    have hB := hComp.1
    have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hp := vb_derivation_sound hComp hT dp ε hε
    have hn := vb_derivation_sound hComp hT dn ε hε
    simp only [vbFormulaValSequent_cons,
      vbFormulaVal_neg hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ] at hp hn
    have hDist := hB.join_distrib hΓB hφB (hB.compl_mem hφB)
    rw [hB.meet_compl hφB, hB.join_zero hΓB, hB.join_comm hΓB hφB,
      hB.join_comm hΓB (hB.compl_mem hφB), hp, hn, hB.meet_self hB.one_mem] at hDist
    exact hDist

/-- **Sentence soundness in `V^B`**: if `T` holds in `V^B`, then every sentence provable from `T`
evaluates to `o` in `V^B`. -/
theorem vb_sound {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢! σ) :
    VBModelsSentence B j m c z o σ := by
  have hEmpty : ∀ _ : ℕ, InBooleanUniverse B (∅ : V) := fun _ ↦ empty_inBooleanUniverse B
  have hSeq := vb_derivation_sound hComp hT hd (fun _ ↦ ∅) hEmpty
  rw [vbFormulaValSequent_singleton hComp hEmpty, vbFormulaVal_emb] at hSeq
  exact hSeq

theorem vb_sound! {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢ σ) :
    VBModelsSentence B j m c z o σ := by
  rcases hd with ⟨d⟩
  exact vb_sound hComp hT d

theorem vb_le_of_provable_allClosure_imp {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀⁰* (φ ➝ ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    ⟨vbFormulaVal B j m c z o e Empty.elim φ,
     vbFormulaVal B j m c z o e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z := by
  have hOne := vb_sound! hComp hT hd
  have hInst := (vbFormulaVal_allClosure_eq_one_iff hComp (ε := Empty.elim)
    (fun a ↦ Empty.elim a) (φ ➝ ψ)).mp hOne e he
  exact (vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a) φ ψ).mp hInst

theorem vb_eq_of_provable_allClosure_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀⁰* (φ ⭤ ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    vbFormulaVal B j m c z o e Empty.elim φ =
      vbFormulaVal B j m c z o e Empty.elim ψ := by
  have hOne := vb_sound! hComp hT hd
  have hInst := (vbFormulaVal_allClosure_eq_one_iff hComp (ε := Empty.elim)
    (fun a ↦ Empty.elim a) (φ ⭤ ψ)).mp hOne e he
  exact (vbFormulaVal_iff_eq_one_iff hComp he (fun a ↦ Empty.elim a) φ ψ).mp hInst

/-- All first-order equality axioms (`𝗘𝗤`) evaluate to `o` in `V^B`. -/
theorem vbModels_eqAxiom {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o (𝗘𝗤 : Theory ℒₛₑₜ) := by
  have hB := hComp.1
  intro σ hσ
  cases hσ with
  | refl =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.refl
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    exact vbEqVal_refl hComp hx
  | symm =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.symm
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he : ∀ i : Fin 2, InBooleanUniverse B ((y :> ![x]) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a)]
    change ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y x⟩ₖ ∈ booleanOrder B m c z
    rw [vbEqVal_symm hComp hx hy]
    exact hB.order_refl (vbEqVal_mem hComp hy hx)
  | trans =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.trans
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he2 : ∀ i : Fin 2, InBooleanUniverse B ((y :> ![x]) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [vbFormulaVal_all_eq_one_iff hComp he2 (fun a ↦ Empty.elim a)]
    intro w hw
    have he3 : ∀ i : Fin 3, InBooleanUniverse B ((w :> y :> ![x]) i) := fun i ↦ Fin.cases hw he2 i
    rw [vbFormulaVal_imp_eq_one_iff hComp he3 (fun a ↦ Empty.elim a)]
    rw [vbFormulaVal_imp hComp he3 (fun a ↦ Empty.elim a)]
    change ⟨vbEqVal B j m c z x y,
      j ‘ ⟨c ‘ (vbEqVal B j m c z y w), vbEqVal B j m c z x w⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    exact (hB.meet_le_iff_le_compl_join_right (vbEqVal_mem hComp hx hy)
      (vbEqVal_mem hComp hy hw) (vbEqVal_mem hComp hx hw)).mp (vbEqVal_trans hComp hx hy hw)
  | funcExt f => exact Empty.elim f
  | relExt r =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.relExt
    rw [vbFormulaVal_allClosure_eq_one_iff hComp (ε := Empty.elim) (fun a ↦ Empty.elim a)]
    intro e he
    cases r with
    | eq =>
      have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
      rw [vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a)]
      rw [vbFormulaVal_imp hComp he (fun a ↦ Empty.elim a)]
      have hConj : vbFormulaVal B j m c z o e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ := by
        change m ‘ ⟨vbEqVal B j m c z (e 0) (e 2),
          m ‘ ⟨vbEqVal B j m c z (e 1) (e 3), o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (vbEqVal_mem hComp h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
        j ‘ ⟨c ‘ (vbEqVal B j m c z (e 0) (e 1)), vbEqVal B j m c z (e 2) (e 3)⟩ₖ⟩ₖ ∈
        booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
        (vbEqVal_mem hComp h0 h1) (vbEqVal_mem hComp h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
            vbEqVal B j m c z (e 0) (e 1)⟩ₖ =
          m ‘ ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 1), vbEqVal B j m c z (e 2) (e 0)⟩ₖ,
            vbEqVal B j m c z (e 3) (e 1)⟩ₖ := by
        rw [vbEqVal_symm hComp h2 h0, vbEqVal_symm hComp h3 h1,
          hB.meet_comm (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
            (vbEqVal_mem hComp h0 h1),
          ← hB.meet_assoc (vbEqVal_mem hComp h0 h1) (vbEqVal_mem hComp h0 h2)
            (vbEqVal_mem hComp h1 h3)]
      rw [hRearr]
      exact vbEqVal_congr hComp h0 h1 h2 h3
    | mem =>
      have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
      rw [vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a)]
      rw [vbFormulaVal_imp hComp he (fun a ↦ Empty.elim a)]
      have hConj : vbFormulaVal B j m c z o e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ := by
        change m ‘ ⟨vbEqVal B j m c z (e 0) (e 2),
          m ‘ ⟨vbEqVal B j m c z (e 1) (e 3), o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (vbEqVal_mem hComp h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
        j ‘ ⟨c ‘ (vbMemVal B j m c z (e 0) (e 1)), vbMemVal B j m c z (e 2) (e 3)⟩ₖ⟩ₖ ∈
        booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
        (vbMemVal_mem hComp h0 h1) (vbMemVal_mem hComp h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
            vbMemVal B j m c z (e 0) (e 1)⟩ₖ =
          m ‘ ⟨m ‘ ⟨vbMemVal B j m c z (e 0) (e 1), vbEqVal B j m c z (e 2) (e 0)⟩ₖ,
            vbEqVal B j m c z (e 3) (e 1)⟩ₖ := by
        rw [vbEqVal_symm hComp h2 h0, vbEqVal_symm hComp h3 h1,
          hB.meet_comm (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
            (vbMemVal_mem hComp h0 h1),
          ← hB.meet_assoc (vbMemVal_mem hComp h0 h1) (vbEqVal_mem hComp h0 h2)
            (vbEqVal_mem hComp h1 h3)]
      rw [hRearr]
      exact vbMemVal_congr hComp h0 h1 h2 h3

/-! ### Part 3: First-Order Semantic Transfer to `V^B` -/

theorem vbModelsTheory_add {B j m c z o : V} {T U : Theory ℒₛₑₜ}
    (hT : VBModelsTheory B j m c z o T) (hU : VBModelsTheory B j m c z o U) :
    VBModelsTheory B j m c z o (T + U) := by
  intro σ hσ
  rcases hσ with hσT | hσU
  · exact hT σ hσT
  · exact hU σ hσU

theorem vbModelsTheory_singleton {B j m c z o : V} {σ : Sentence ℒₛₑₜ}
    (hσ : VBModelsSentence B j m c z o σ) :
    VBModelsTheory B j m c z o ({σ} : Theory ℒₛₑₜ) := by
  intro τ hτ
  rw [Set.mem_singleton_iff.mp hτ]
  exact hσ

/-- **Boolean-Valued Transfer Principle**: if `T` extends `𝗘𝗤` and evaluates to `o` in `V^B`, then
any sentence holding in every `SetStructure` model of `T` evaluates to `o` in `V^B`. -/
theorem vb_models_of_models {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (T : SetTheory) [𝗘𝗤 ⪯ T] (hT : VBModelsTheory B j m c z o T)
    (σ : Sentence ℒₛₑₜ)
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M ⊧ₘ* T], M ⊧ₘ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_sound! hComp hT (provable_of_models.{0} T σ H)

/-- Semantic transfer for universally closed implications `∀⁰* (φ ➝ ψ)` on `V^B`. -/
theorem vb_le_of_models_allClosure_imp {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (T : SetTheory) [𝗘𝗤 ⪯ T] (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M ⊧ₘ* T], M ⊧ₘ ∀⁰* (φ ➝ ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    ⟨vbFormulaVal B j m c z o e Empty.elim φ,
     vbFormulaVal B j m c z o e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z :=
  vb_le_of_provable_allClosure_imp hComp hT (provable_of_models.{0} T (∀⁰* (φ ➝ ψ)) H) he

/-- Semantic transfer for universally closed biconditionals `∀⁰* (φ ⭤ ψ)` on `V^B`. -/
theorem vb_eq_of_models_allClosure_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (T : SetTheory) [𝗘𝗤 ⪯ T] (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M ⊧ₘ* T], M ⊧ₘ ∀⁰* (φ ⭤ ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    vbFormulaVal B j m c z o e Empty.elim φ =
      vbFormulaVal B j m c z o e Empty.elim ψ :=
  vb_eq_of_provable_allClosure_iff hComp hT (provable_of_models.{0} T (∀⁰* (φ ⭤ ψ)) H) he

/-! ### Part 4: General `V^B` Name Builders and Constant-`o` Names -/

/-- Any internal function `f ∈ B ^ D` whose domain `D` consists of elements of `V^B` belongs to
`V^B` (pure `ZF` via Replacement on `vbRank`). -/
theorem inBooleanUniverse_of_function_to_carrier {B D f : V}
    (hf : f ∈ B ^ D) (hD : ∀ t ∈ D, InBooleanUniverse B t) :
    InBooleanUniverse B f := by
  letI := vbRank.definable B
  obtain ⟨R, hR⟩ := replacement_exists_on_of_definableFunction D (fun t ↦ succ (vbRank B t))
    (by definability)
  have hRord : ∀ γ ∈ R, IsOrdinal γ := by
    intro γ hγ
    obtain ⟨t, _, rfl⟩ := (hR γ).mp hγ
    have hOrd := vbRank_isOrdinal B t
    exact IsOrdinal.succ (α := vbRank B t)
  have hα : IsOrdinal (⋃ˢ R) := IsOrdinal.sUnion hRord
  have hDSub : D ⊆ vbStage B (⋃ˢ R) := by
    intro t ht
    have htStage := mem_vbStage_succ_vbRank (hD t ht)
    have hRankOrd := vbRank_isOrdinal B t
    have hMemR : succ (vbRank B t) ∈ R := (hR _).mpr ⟨t, ht, rfl⟩
    exact vbStage_mono B (IsOrdinal.succ (α := vbRank B t)) hα
      (subset_sUnion_of_mem hMemR) t htStage
  refine ⟨succ (⋃ˢ R), IsOrdinal.succ (α := ⋃ˢ R), ?_⟩
  rw [vbStage_succ B hα]
  exact mem_vbSuccStep_iff_exists_function.mpr ⟨D, hDSub, hf⟩

/-- The constant-`o` `V^B`-name with domain `D`: `D ×ˢ {o}`. -/
noncomputable def vbConstOne (o D : V) : V := D ×ˢ ({o} : V)

instance vbConstOne.definable : ℒₛₑₜ-function₂[V] vbConstOne := by
  unfold vbConstOne
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem vbConstOne_mem_function {B o D : V} (ho : o ∈ B) :
    vbConstOne o D ∈ B ^ D := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨t, ht, y, hy, rfl⟩ := mem_prod_iff.mp hp
    rw [mem_singleton_iff.mp hy]
    exact kpair_mem_iff.mpr ⟨ht, ho⟩
  · intro t ht
    refine ⟨o, kpair_mem_iff.mpr ⟨ht, mem_singleton_iff.mpr rfl⟩, ?_⟩
    intro y hy
    exact mem_singleton_iff.mp (kpair_mem_iff.mp hy).2

omit [V ⊧ₘ* 𝗭𝗙] in
theorem domain_vbConstOne {o D : V} : domain (vbConstOne o D) = D := by
  ext t
  rw [mem_domain_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact (kpair_mem_iff.mp hy).1
  · intro ht
    exact ⟨o, kpair_mem_iff.mpr ⟨ht, mem_singleton_iff.mpr rfl⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem vbConstOne_apply {o D t : V} (ht : t ∈ D) : (vbConstOne o D) ‘ t = o := by
  have hf : vbConstOne o D ∈ ({o} : V) ^ D := vbConstOne_mem_function (mem_singleton_iff.mpr rfl)
  exact value_eq_of_kpair_mem hf (kpair_mem_iff.mpr ⟨ht, mem_singleton_iff.mpr rfl⟩)

theorem vbConstOne_inBooleanUniverse {B j m c z o D : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : ∀ t ∈ D, InBooleanUniverse B t) :
    InBooleanUniverse B (vbConstOne o D) :=
  inBooleanUniverse_of_function_to_carrier (vbConstOne_mem_function hB.one_mem) hD

/-- Membership in a constant-`o` name `vbConstOne o D` is the family join `⋁_{t ∈ D} ‖w = t‖`. -/
theorem vbMemVal_vbConstOne_isFamilyJoin {B j m c z o D w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : ∀ t ∈ D, InBooleanUniverse B t) (hw : InBooleanUniverse B w) :
    IsBooleanFamilyJoin B m c z D (fun t ↦ vbEqVal B j m c z w t)
      (vbMemVal B j m c z w (vbConstOne o D)) := by
  have hB := hComp.1
  have hJoin := vbMemVal_isFamilyJoin hComp hw (vbConstOne_inBooleanUniverse hB hD)
  rw [domain_vbConstOne] at hJoin
  refine ⟨hJoin.1, ?_, ?_⟩
  · intro t ht
    have hInst := hJoin.2.1 t ht
    dsimp only at hInst
    rw [vbConstOne_apply ht, hB.meet_one (vbEqVal_mem hComp hw (hD t ht))] at hInst
    exact hInst
  · intro d hd hUb
    apply hJoin.2.2 d hd
    intro t ht
    dsimp only
    rw [vbConstOne_apply ht, hB.meet_one (vbEqVal_mem hComp hw (hD t ht))]
    exact hUb t ht

theorem vbEqVal_le_vbMemVal_vbConstOne {B j m c z o D w t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : ∀ s ∈ D, InBooleanUniverse B s) (hw : InBooleanUniverse B w) (ht : t ∈ D) :
    ⟨vbEqVal B j m c z w t, vbMemVal B j m c z w (vbConstOne o D)⟩ₖ ∈ booleanOrder B m c z :=
  (vbMemVal_vbConstOne_isFamilyJoin hComp hD hw).2.1 t ht

theorem vbMemVal_vbConstOne_eq_one_of_mem {B j m c z o D t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : ∀ s ∈ D, InBooleanUniverse B s) (ht : t ∈ D) :
    vbMemVal B j m c z t (vbConstOne o D) = o := by
  have hLe := vbEqVal_le_vbMemVal_vbConstOne hComp hD (hD t ht) ht
  rw [vbEqVal_refl hComp (hD t ht)] at hLe
  exact hComp.1.eq_one_of_one_le
    (vbMemVal_mem hComp (hD t ht) (vbConstOne_inBooleanUniverse hComp.1 hD)) hLe

end LO.FirstOrder.SetTheory
