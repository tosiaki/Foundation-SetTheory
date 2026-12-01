module

public import Foundation.FirstOrder.SetTheory.BooleanValuedModel

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Boolean-Valued Propositional, Predicate, and Equality Logic Soundness

For any Boolean-valued structure `(B, j, m, c, z, o, M, eqV, memV)` over a complete Boolean
algebra in pure `Z`, we prove:
1. **Boolean-valued sequent soundness** (`derivation_sound`, `sound`, `sound!`): every sequent
   derivable in first-order classical logic from a theory `T` holding with value `o` evaluates to
   `o`; in particular `T ⊢ σ → ⟦σ⟧ = o`, `T ⊢ ∀⁰* (φ ➝ ψ) → ⟦φ⟧ ≤_B ⟦ψ⟧`, and
   `T ⊢ ∀⁰* (φ ⭤ ψ) → ⟦φ⟧ = ⟦ψ⟧`.
2. **Equality axioms (`𝗘𝗤`)** (`booleanModels_eqAxiom`, `sound_eqAxiom`): all first-order equality
   axioms evaluate to `o`, so every theorem of first-order logic with equality (`𝗘𝗤 ⊢ σ`) has
   Boolean value `o`.
3. **Direct substitutivity of equality** (`booleanVal_congr_update`, `booleanVal_congr_head`,
   `booleanVal_eq_of_eqVal_eq_one`, `eqVal_eq_one_equiv`): for any formula `φ`,
   `⟦x = y⟧ ⊓ ⟦φ(x, …)⟧ ≤_B ⟦φ(y, …)⟧`, and `⟦x = y⟧ = o` is an equivalence relation on `M`
   preserving the Boolean truth value (and validity `= o`) of every formula.
4. **Derived propositional and predicate rules**: modus ponens, transitivity of implication and
   biconditional, conjunction/disjunction/negation rules, and quantifier introduction/elimination. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-! ### Boolean Residuation Helpers -/

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Boolean residuation (Heyting adjunction): `a ⊓ b ≤_B d ↔ b ≤_B c ‘ a ⊔ d`. -/
theorem meet_le_iff_le_compl_join {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ⟨m ‘ ⟨a, b⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z ↔
      ⟨b, j ‘ ⟨c ‘ a, d⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  simp only [mem_booleanOrder, hb, hd, h.meet_mem ha hb, h.join_mem (h.compl_mem ha) hd,
    true_and, booleanDifference]
  rw [h.deMorgan_join (h.compl_mem ha) hd, h.compl_involutive ha,
    h.meet_assoc ha hb (h.compl_mem hd), h.meet_comm ha (h.meet_mem hb (h.compl_mem hd)),
    h.meet_assoc hb (h.compl_mem hd) ha, h.meet_comm (h.compl_mem hd) ha]

/-- Contrapositive form of congruence: if `e ⊓ a ≤_B b` and `e ⊓ b ≤_B a`, then
`e ⊓ c ‘ a ≤_B c ‘ b`. -/
theorem meet_le_compl_of_meet_le {e a b : V} (he : e ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (hba : ⟨m ‘ ⟨e, b⟩ₖ, a⟩ₖ ∈ booleanOrder B m c z) :
    ⟨m ‘ ⟨e, c ‘ a⟩ₖ, c ‘ b⟩ₖ ∈ booleanOrder B m c z := by
  have h1 := (h.meet_le_iff_le_compl_join he hb ha).mp hba
  have h2 := (h.compl_le_compl_iff hb (h.join_mem (h.compl_mem he) ha)).mpr h1
  rw [h.deMorgan_join (h.compl_mem he) ha, h.compl_involutive he] at h2
  exact h2

/-- Currying for Boolean order: `(a ⊓ b) ≤_B d ↔ a ≤_B c ‘ b ⊔ d`. -/
theorem meet_le_iff_le_compl_join_right {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ⟨m ‘ ⟨a, b⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z ↔
      ⟨a, j ‘ ⟨c ‘ b, d⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  rw [h.meet_comm ha hb]
  exact h.meet_le_iff_le_compl_join hb ha hd

end IsBooleanAlgebraOn

/-! ### Sequent Valuation and First-Order Soundness -/

/-- Boolean truth value of a one-sided sequent `Γ` (finite join of its formulas, with `[] ↦ z`). -/
noncomputable def booleanValSequent (B j m c z o M eqV memV : V)
    (ε : ℕ → V) : Sequent ℒₛₑₜ → V
  | [] => z
  | φ :: Γ => j ‘ ⟨booleanVal B j m c z o M eqV memV ![] ε φ,
                   booleanValSequent B j m c z o M eqV memV ε Γ⟩ₖ

@[simp] theorem booleanValSequent_nil {B j m c z o M eqV memV : V} (ε : ℕ → V) :
    booleanValSequent B j m c z o M eqV memV ε [] = z := rfl

@[simp] theorem booleanValSequent_cons {B j m c z o M eqV memV : V} (ε : ℕ → V)
    (φ : SyntacticFormula ℒₛₑₜ) (Γ : Sequent ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV ε (φ :: Γ) =
      j ‘ ⟨booleanVal B j m c z o M eqV memV ![] ε φ,
           booleanValSequent B j m c z o M eqV memV ε Γ⟩ₖ := rfl

theorem booleanValSequent_shifts {B j m c z o M eqV memV : V}
    (ε : ℕ → V) (a : V) (Γ : Sequent ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV (a :>ₙ ε) (Γ⁺) =
      booleanValSequent B j m c z o M eqV memV ε Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih =>
    change booleanValSequent B j m c z o M eqV memV (a :>ₙ ε) (Rewriting.shift φ :: Γ⁺) = _
    simp only [booleanValSequent_cons, booleanVal_shift, ih]

namespace IsBooleanValuedStructureOn
variable {B j m c z o M eqV memV : V} (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
include h

theorem booleanValSequent_mem {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) (Γ : Sequent ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV ε Γ ∈ B := by
  have hB := h.isBoolean
  induction Γ with
  | nil => exact hB.zero_mem
  | cons φ Γ ih =>
    exact hB.join_mem (h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ) ih

theorem booleanVal_le_sequent {ε : ℕ → V} (hε : ∀ k, ε k ∈ M)
    {φ : SyntacticFormula ℒₛₑₜ} {Γ : Sequent ℒₛₑₜ} (hMem : φ ∈ Γ) :
    ⟨booleanVal B j m c z o M eqV memV ![] ε φ,
     booleanValSequent B j m c z o M eqV memV ε Γ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  induction Γ with
  | nil => cases hMem
  | cons ψ Γ ih =>
    have hψB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := h.booleanValSequent_mem hε Γ
    rcases List.mem_cons.mp hMem with rfl | hIn
    · exact hB.le_join_left hψB hΓB
    · exact hB.order_trans (h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ) hΓB
        (hB.join_mem hψB hΓB) (ih hIn) (hB.le_join_right hψB hΓB)

theorem booleanValSequent_mono {ε : ℕ → V} (hε : ∀ k, ε k ∈ M)
    {Δ Γ : Sequent ℒₛₑₜ} (hSub : Δ ⊆ Γ) :
    ⟨booleanValSequent B j m c z o M eqV memV ε Δ,
     booleanValSequent B j m c z o M eqV memV ε Γ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  have hΓB := h.booleanValSequent_mem hε Γ
  induction Δ with
  | nil => exact hB.zero_le hΓB
  | cons φ Δ ih =>
    have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hΔB := h.booleanValSequent_mem hε Δ
    exact hB.join_le hφB hΔB hΓB
      (h.booleanVal_le_sequent hε (hSub (List.mem_cons_self ..)))
      (ih (fun ψ hψ ↦ hSub (List.mem_cons_of_mem φ hψ)))

theorem booleanValSequent_singleton {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) (φ : SyntacticFormula ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV ε [φ] =
      booleanVal B j m c z o M eqV memV ![] ε φ :=
  h.isBoolean.join_zero (h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ)

/-- **Boolean-Valued Sequent Soundness**: if every sentence in `T` evaluates to `o`, then every
sequent derivable from `T` in first-order classical logic evaluates to `o` under every assignment
`ε : ℕ → M`. -/
theorem derivation_sound {T : Theory ℒₛₑₜ}
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {Γ : Sequent ℒₛₑₜ} :
    (T : Schema ℒₛₑₜ) ⟹ Γ →
      ∀ (ε : ℕ → V), (∀ k, ε k ∈ M) →
        booleanValSequent B j m c z o M eqV memV ε Γ = o
  | .axm (φ := φ) hφ => fun ε hε ↦ by
    rcases hφ with ⟨σ, hσT, rfl⟩
    rw [h.booleanValSequent_singleton hε, booleanVal_emb]
    exact hT σ hσT
  | .axL r v => fun ε hε ↦ by
    have hB := h.isBoolean
    simp only [booleanValSequent_cons, booleanValSequent_nil]
    have hRelB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    have hNeg : booleanVal B j m c z o M eqV memV ![] ε (.nrel r v) =
        c ‘ (booleanVal B j m c z o M eqV memV ![] ε (.rel r v)) :=
      h.booleanVal_neg (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    rw [hNeg, hB.join_zero (hB.compl_mem hRelB), hB.join_compl hRelB]
  | .verum => fun _ _ ↦ h.isBoolean.join_zero h.isBoolean.one_mem
  | .or (Γ := Γ) (φ := φ) (ψ := ψ) d => fun ε hε ↦ by
    have hB := h.isBoolean
    have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hψB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := h.booleanValSequent_mem hε Γ
    simp only [booleanValSequent_cons, booleanVal_or]
    rw [hB.join_assoc hφB hψB hΓB]
    exact derivation_sound hT d ε hε
  | .and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq => fun ε hε ↦ by
    have hB := h.isBoolean
    have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hψB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := h.booleanValSequent_mem hε Γ
    have hdp := derivation_sound hT dp ε hε
    have hdq := derivation_sound hT dq ε hε
    simp only [booleanValSequent_cons] at hdp hdq ⊢
    rw [booleanVal_and, hB.join_comm (hB.meet_mem hφB hψB) hΓB, hB.join_distrib hΓB hφB hψB,
      hB.join_comm hΓB hφB, hB.join_comm hΓB hψB, hdp, hdq, hB.meet_self hB.one_mem]
  | .all (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    have hB := h.isBoolean
    have hΓB := h.booleanValSequent_mem hε Γ
    have hMeet := h.booleanVal_all_isFamilyMeet (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hLow : ∀ a ∈ M, ⟨c ‘ (booleanValSequent B j m c z o M eqV memV ε Γ),
        booleanVal B j m c z o M eqV memV ![a] ε φ⟩ₖ ∈ booleanOrder B m c z := by
      intro a ha
      have hInst := derivation_sound hT d (a :>ₙ ε)
        (fun k ↦ match k with | 0 => ha | k + 1 => hε k)
      simp only [booleanValSequent_cons, booleanVal_free_zero, booleanValSequent_shifts] at hInst
      have hφaB := h.booleanVal_mem (e := ![a]) (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact ha) hε φ
      rw [hB.join_comm hφaB hΓB] at hInst
      exact (hB.compl_le_iff_join_eq_one hΓB hφaB).mpr hInst
    have hLe : ⟨c ‘ (booleanValSequent B j m c z o M eqV memV ε Γ),
        booleanVal B j m c z o M eqV memV ![] ε (∀⁰ φ)⟩ₖ ∈ booleanOrder B m c z := by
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
    simp only [booleanValSequent_cons]
    rw [hB.join_comm hMeet.1 hΓB]
    exact hJoinOne
  | .exs (Γ := Γ) (φ := φ) t d => fun ε hε ↦ by
    have hB := h.isBoolean
    have htM : t.valm V ![] ε ∈ M := by
      cases t with
      | bvar i => exact Fin.elim0 i
      | fvar k => exact hε k
      | func f _ => exact Empty.elim f
    have hΓB := h.booleanValSequent_mem hε Γ
    have hJoin := h.booleanVal_exs_isFamilyJoin (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have htLe : ⟨booleanVal B j m c z o M eqV memV ![] ε (φ/[t]),
        booleanVal B j m c z o M eqV memV ![] ε (∃⁰ φ)⟩ₖ ∈ booleanOrder B m c z := by
      rw [booleanVal_subst_single]
      have hCons : (t.valm V ![] ε :> (![] : Fin 0 → V)) = ![t.valm V ![] ε] := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rfl
      rw [← hCons]
      exact hJoin.2.1 _ htM
    have hInst := derivation_sound hT d ε hε
    simp only [booleanValSequent_cons] at hInst ⊢
    have hLe := hB.join_mono (h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε (φ/[t]))
      hJoin.1 hΓB hΓB htLe (hB.order_refl hΓB)
    rw [hInst] at hLe
    exact hB.eq_one_of_one_le (hB.join_mem hJoin.1 hΓB) hLe
  | .wk (Δ := Δ) (Γ := Γ) d hSub => fun ε hε ↦ by
    have hB := h.isBoolean
    have hLe := h.booleanValSequent_mono hε hSub
    rw [derivation_sound hT d ε hε] at hLe
    exact hB.eq_one_of_one_le (h.booleanValSequent_mem hε Γ) hLe
  | .cut (Γ := Γ) (φ := φ) dp dn => fun ε hε ↦ by
    have hB := h.isBoolean
    have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hΓB := h.booleanValSequent_mem hε Γ
    have hp := derivation_sound hT dp ε hε
    have hn := derivation_sound hT dn ε hε
    simp only [booleanValSequent_cons, h.booleanVal_neg (e := ![]) (fun i ↦ Fin.elim0 i) hε φ] at hp hn
    have hDist := hB.join_distrib hΓB hφB (hB.compl_mem hφB)
    rw [hB.meet_compl hφB, hB.join_zero hΓB, hB.join_comm hΓB hφB,
      hB.join_comm hΓB (hB.compl_mem hφB), hp, hn, hB.meet_self hB.one_mem] at hDist
    exact hDist

/-- **Boolean-Valued Sentence Soundness**: if `M` is nonempty and `T` holds in the Boolean-valued
structure, then every sentence provable from `T` evaluates to `o`. -/
theorem sound {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢! σ) :
    BooleanModelsSentence B j m c z o M eqV memV σ := by
  obtain ⟨x₀, hx₀⟩ := hNe
  have hSeq := h.derivation_sound hT hd (fun _ ↦ x₀) (fun _ ↦ hx₀)
  rw [h.booleanValSequent_singleton (fun _ ↦ hx₀), booleanVal_emb] at hSeq
  exact hSeq

theorem sound! {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢ σ) :
    BooleanModelsSentence B j m c z o M eqV memV σ := by
  rcases hd with ⟨d⟩
  exact h.sound hNe hT d

theorem derivable_singleton_eq_one {T : Theory ℒₛₑₜ}
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {φ : SyntacticFormula ℒₛₑₜ} (hd : (T : Schema ℒₛₑₜ) ⟹! [φ])
    {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) :
    booleanVal B j m c z o M eqV memV ![] ε φ = o := by
  rcases hd with ⟨d⟩
  have hSeq := h.derivation_sound hT d ε hε
  rwa [h.booleanValSequent_singleton hε] at hSeq

/-- If `φ ➝ ψ` is derivable from `T` (which holds with value `o`), then `⟦φ⟧ ≤_B ⟦ψ⟧`. -/
theorem le_of_derivable_imp {T : Theory ℒₛₑₜ}
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {φ ψ : SyntacticFormula ℒₛₑₜ} (hd : (T : Schema ℒₛₑₜ) ⟹! [φ ➝ ψ])
    {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV ![] ε φ,
     booleanVal B j m c z o M eqV memV ![] ε ψ⟩ₖ ∈ booleanOrder B m c z :=
  (h.booleanVal_imp_eq_one_iff (fun i ↦ Fin.elim0 i) hε φ ψ).mp
    (h.derivable_singleton_eq_one hT hd hε)

/-- If `φ ⭤ ψ` is derivable from `T` (which holds with value `o`), then `⟦φ⟧ = ⟦ψ⟧`. -/
theorem eq_of_derivable_iff {T : Theory ℒₛₑₜ}
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {φ ψ : SyntacticFormula ℒₛₑₜ} (hd : (T : Schema ℒₛₑₜ) ⟹! [φ ⭤ ψ])
    {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) :
    booleanVal B j m c z o M eqV memV ![] ε φ =
      booleanVal B j m c z o M eqV memV ![] ε ψ :=
  (h.booleanVal_iff_eq_one_iff (fun i ↦ Fin.elim0 i) hε φ ψ).mp
    (h.derivable_singleton_eq_one hT hd hε)

/-- Universal closure `∀⁰* φ` evaluates to `o` iff every `M`-tuple makes `φ` evaluate to `o`. -/
theorem booleanVal_allClosure_eq_one_iff {ξ : Type*} {k : ℕ}
    {e : Fin 0 → V} {ε : ξ → V} (hε : ∀ a, ε a ∈ M) (φ : Semiformula ℒₛₑₜ ξ k) :
    booleanVal B j m c z o M eqV memV e ε (∀⁰* φ) = o ↔
      ∀ e' : Fin k → V, (∀ i, e' i ∈ M) → booleanVal B j m c z o M eqV memV e' ε φ = o := by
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
      have hStep := (h.booleanVal_all_eq_one_iff (fun i ↦ he' i.succ) hε φ).mp
        (hAll (fun i ↦ e' i.succ) (fun i ↦ he' i.succ)) (e' 0) (he' 0)
      have hCons : (e' 0 :> fun i ↦ e' i.succ) = e' := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [hCons] at hStep
    · intro hAll e' he'
      refine (h.booleanVal_all_eq_one_iff he' hε φ).mpr fun x hx ↦ ?_
      exact hAll (x :> e') (fun i ↦ Fin.cases hx he' i)

/-- If `T ⊢ ∀⁰* (φ ➝ ψ)`, then `⟦φ⟧_e ≤_B ⟦ψ⟧_e` for every `M`-tuple `e`. -/
theorem le_of_provable_allClosure_imp {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀⁰* (φ ➝ ψ))
    {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV e Empty.elim φ,
     booleanVal B j m c z o M eqV memV e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z := by
  have hOne := h.sound! hNe hT hd
  have hInst := (h.booleanVal_allClosure_eq_one_iff (fun a ↦ Empty.elim a) (φ ➝ ψ)).mp hOne e he
  exact (h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a) φ ψ).mp hInst

/-- If `T ⊢ ∀⁰* (φ ⭤ ψ)`, then `⟦φ⟧_e = ⟦ψ⟧_e` for every `M`-tuple `e`. -/
theorem eq_of_provable_allClosure_iff {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀⁰* (φ ⭤ ψ))
    {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    booleanVal B j m c z o M eqV memV e Empty.elim φ =
      booleanVal B j m c z o M eqV memV e Empty.elim ψ := by
  have hOne := h.sound! hNe hT hd
  have hInst := (h.booleanVal_allClosure_eq_one_iff (fun a ↦ Empty.elim a) (φ ⭤ ψ)).mp hOne e he
  exact (h.booleanVal_iff_eq_one_iff he (fun a ↦ Empty.elim a) φ ψ).mp hInst

/-! ### Equality Axioms (`𝗘𝗤`) Evaluate to `o` -/

/-- All first-order equality axioms (`𝗘𝗤`) evaluate to `o` in every Boolean-valued structure. -/
theorem booleanModels_eqAxiom :
    BooleanModelsTheory B j m c z o M eqV memV (𝗘𝗤 : Theory ℒₛₑₜ) := by
  have hB := h.isBoolean
  intro σ hσ
  cases hσ with
  | refl =>
    unfold BooleanModelsSentence Theory.Eq.refl
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    exact h.eqVal_refl hx
  | symm =>
    unfold BooleanModelsSentence Theory.Eq.symm
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he : ∀ i : Fin 2, (y :> ![x]) i ∈ M := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a)]
    change ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, x⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rw [h.eqVal_symm hx hy]
    exact hB.order_refl (h.eqVal_mem hy hx)
  | trans =>
    unfold BooleanModelsSentence Theory.Eq.trans
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he2 : ∀ i : Fin 2, (y :> ![x]) i ∈ M := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [h.booleanVal_all_eq_one_iff he2 (fun a ↦ Empty.elim a)]
    intro w hw
    have he3 : ∀ i : Fin 3, (w :> y :> ![x]) i ∈ M := fun i ↦ Fin.cases hw he2 i
    rw [h.booleanVal_imp_eq_one_iff he3 (fun a ↦ Empty.elim a)]
    rw [h.booleanVal_imp he3 (fun a ↦ Empty.elim a)]
    change ⟨eqV ‘ ⟨x, y⟩ₖ, j ‘ ⟨c ‘ (eqV ‘ ⟨y, w⟩ₖ), eqV ‘ ⟨x, w⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    exact (hB.meet_le_iff_le_compl_join_right (h.eqVal_mem hx hy) (h.eqVal_mem hy hw)
      (h.eqVal_mem hx hw)).mp (h.eqVal_trans hx hy hw)
  | funcExt f => exact Empty.elim f
  | relExt r =>
    unfold BooleanModelsSentence Theory.Eq.relExt
    rw [h.booleanVal_allClosure_eq_one_iff (fun a ↦ Empty.elim a)]
    intro e he
    cases r with
    | eq =>
      have h0 : e 0 ∈ M := he 0
      have h1 : e 1 ∈ M := he 1
      have h2 : e 2 ∈ M := he 2
      have h3 : e 3 ∈ M := he 3
      rw [h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a)]
      rw [h.booleanVal_imp he (fun a ↦ Empty.elim a)]
      have hConj : booleanVal B j m c z o M eqV memV e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ := by
        change m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, m ‘ ⟨eqV ‘ ⟨e 1, e 3⟩ₖ, o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (h.eqVal_mem h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ,
        j ‘ ⟨c ‘ (eqV ‘ ⟨e 0, e 1⟩ₖ), eqV ‘ ⟨e 2, e 3⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3))
        (h.eqVal_mem h0 h1) (h.eqVal_mem h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ, eqV ‘ ⟨e 0, e 1⟩ₖ⟩ₖ =
          m ‘ ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 1⟩ₖ, eqV ‘ ⟨e 2, e 0⟩ₖ⟩ₖ, eqV ‘ ⟨e 3, e 1⟩ₖ⟩ₖ := by
        rw [h.eqVal_symm h2 h0, h.eqVal_symm h3 h1,
          hB.meet_comm (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)) (h.eqVal_mem h0 h1),
          ← hB.meet_assoc (h.eqVal_mem h0 h1) (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)]
      rw [hRearr]
      exact h.eqVal_congr h0 h1 h2 h3
    | mem =>
      have h0 : e 0 ∈ M := he 0
      have h1 : e 1 ∈ M := he 1
      have h2 : e 2 ∈ M := he 2
      have h3 : e 3 ∈ M := he 3
      rw [h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a)]
      rw [h.booleanVal_imp he (fun a ↦ Empty.elim a)]
      have hConj : booleanVal B j m c z o M eqV memV e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ := by
        change m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, m ‘ ⟨eqV ‘ ⟨e 1, e 3⟩ₖ, o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (h.eqVal_mem h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ,
        j ‘ ⟨c ‘ (memV ‘ ⟨e 0, e 1⟩ₖ), memV ‘ ⟨e 2, e 3⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3))
        (h.memVal_mem h0 h1) (h.memVal_mem h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ, memV ‘ ⟨e 0, e 1⟩ₖ⟩ₖ =
          m ‘ ⟨m ‘ ⟨memV ‘ ⟨e 0, e 1⟩ₖ, eqV ‘ ⟨e 2, e 0⟩ₖ⟩ₖ, eqV ‘ ⟨e 3, e 1⟩ₖ⟩ₖ := by
        rw [h.eqVal_symm h2 h0, h.eqVal_symm h3 h1,
          hB.meet_comm (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)) (h.memVal_mem h0 h1),
          ← hB.meet_assoc (h.memVal_mem h0 h1) (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)]
      rw [hRearr]
      exact h.memVal_congr h0 h1 h2 h3

/-- Every sentence provable in first-order logic with equality (`𝗘𝗤 ⊢ σ`) evaluates to `o`. -/
theorem sound_eqAxiom (hNe : IsNonempty M) {σ : Sentence ℒₛₑₜ} (hd : (𝗘𝗤 : Theory ℒₛₑₜ) ⊢ σ) :
    BooleanModelsSentence B j m c z o M eqV memV σ :=
  h.sound! hNe h.booleanModels_eqAxiom hd

theorem le_of_eq_provable_imp (hNe : IsNonempty M) {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (hd : (𝗘𝗤 : Theory ℒₛₑₜ) ⊢ ∀⁰* (φ ➝ ψ)) {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV e Empty.elim φ,
     booleanVal B j m c z o M eqV memV e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z :=
  h.le_of_provable_allClosure_imp hNe h.booleanModels_eqAxiom hd he

theorem eq_of_eq_provable_iff (hNe : IsNonempty M) {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (hd : (𝗘𝗤 : Theory ℒₛₑₜ) ⊢ ∀⁰* (φ ⭤ ψ)) {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    booleanVal B j m c z o M eqV memV e Empty.elim φ =
      booleanVal B j m c z o M eqV memV e Empty.elim ψ :=
  h.eq_of_provable_allClosure_iff hNe h.booleanModels_eqAxiom hd he

/-! ### Direct Substitutivity of Equality for Arbitrary Formulas -/

private theorem eqVal_le_term_update {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (k : Fin n) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (t : Semiterm ℒₛₑₜ ξ n) :
    ⟨eqV ‘ ⟨x, y⟩ₖ,
     eqV ‘ ⟨t.valm V (Function.update e k x) ε,
            t.valm V (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  cases t with
  | bvar i =>
    by_cases hik : i = k
    · subst hik
      simp only [Semiterm.val_bvar, Function.update_self]
      exact hB.order_refl (h.eqVal_mem hx hy)
    · simp only [Semiterm.val_bvar, Function.update_of_ne hik]
      rw [h.eqVal_refl (he i)]
      exact hB.le_one (h.eqVal_mem hx hy)
  | fvar a =>
    simp only [Semiterm.val_fvar]
    rw [h.eqVal_refl (hε a)]
    exact hB.le_one (h.eqVal_mem hx hy)
  | func f _ => exact Empty.elim f

omit [Nonempty V] [V ⊧ₘ* 𝗭] h in
private theorem update_mem {n : ℕ} {e : Fin n → V} (he : ∀ i, e i ∈ M)
    (k : Fin n) {x : V} (hx : x ∈ M) : ∀ i, Function.update e k x i ∈ M := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hx
  · simpa [Function.update_of_ne hik] using he i

/-- **Boolean Substitutivity of Equality** for arbitrary formulas `φ : Semiformula ℒₛₑₜ ξ n` at
any variable position `k : Fin n`: `⟦x = y⟧ ⊓ ⟦φ(x)⟧ ≤_B ⟦φ(y)⟧`. -/
theorem booleanVal_congr_update {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (k : Fin n) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (φ : Semiformula ℒₛₑₜ ξ n) :
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, booleanVal B j m c z o M eqV memV (Function.update e k x) ε φ⟩ₖ,
     booleanVal B j m c z o M eqV memV (Function.update e k y) ε φ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  induction φ with
  | verum =>
    exact hB.le_one (hB.meet_mem (h.eqVal_mem hx hy) hB.one_mem)
  | falsum =>
    change ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, z⟩ₖ, z⟩ₖ ∈ booleanOrder B m c z
    rw [hB.meet_zero (h.eqVal_mem hx hy)]
    exact hB.order_refl hB.zero_mem
  | rel r v =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have htM {m' : ℕ} {t : Semiterm ℒₛₑₜ ξ m'} {e' : Fin m' → V} (he' : ∀ i, e' i ∈ M) :
        t.valm V e' ε ∈ M := by
      cases t with
      | bvar i => exact he' i
      | fvar a => exact hε a
      | func f _ => exact Empty.elim f
    have hEqXY := h.eqVal_mem hx hy
    cases r with
    | eq =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).valm V (Function.update e k y) ε,
                 (v 0).valm V (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht0y ht0x]
        exact h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).valm V (Function.update e k y) ε,
                 (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht1y ht1x]
        exact h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0y ht0x
      have hE1 := h.eqVal_mem ht1y ht1x
      have hAx := h.eqVal_mem ht0x ht1x
      have hStep1 : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
            (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ,
          m ‘ ⟨m ‘ ⟨eqV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
              (v 1).valm V (Function.update e k x) ε⟩ₖ,
            eqV ‘ ⟨(v 0).valm V (Function.update e k y) ε,
              (v 0).valm V (Function.update e k x) ε⟩ₖ⟩ₖ,
          eqV ‘ ⟨(v 1).valm V (Function.update e k y) ε,
            (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.le_meet (hB.meet_mem hAx hE0) hE1 (hB.meet_mem hEqXY hAx)
        · exact hB.le_meet hAx hE0 (hB.meet_mem hEqXY hAx) (hB.meet_le_right hEqXY hAx)
            (hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE0 (hB.meet_le_left hEqXY hAx) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE1 (hB.meet_le_left hEqXY hAx) hLe1
      exact hB.order_trans (hB.meet_mem hEqXY hAx) (hB.meet_mem (hB.meet_mem hAx hE0) hE1)
        (h.eqVal_mem ht0y ht1y) hStep1 (h.eqVal_congr ht0x ht1x ht0y ht1y)
    | mem =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).valm V (Function.update e k y) ε,
                 (v 0).valm V (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht0y ht0x]
        exact h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).valm V (Function.update e k y) ε,
                 (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht1y ht1x]
        exact h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0y ht0x
      have hE1 := h.eqVal_mem ht1y ht1x
      have hAx := h.memVal_mem ht0x ht1x
      have hStep1 : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, memV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
            (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ,
          m ‘ ⟨m ‘ ⟨memV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
              (v 1).valm V (Function.update e k x) ε⟩ₖ,
            eqV ‘ ⟨(v 0).valm V (Function.update e k y) ε,
              (v 0).valm V (Function.update e k x) ε⟩ₖ⟩ₖ,
          eqV ‘ ⟨(v 1).valm V (Function.update e k y) ε,
            (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.le_meet (hB.meet_mem hAx hE0) hE1 (hB.meet_mem hEqXY hAx)
        · exact hB.le_meet hAx hE0 (hB.meet_mem hEqXY hAx) (hB.meet_le_right hEqXY hAx)
            (hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE0 (hB.meet_le_left hEqXY hAx) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE1 (hB.meet_le_left hEqXY hAx) hLe1
      exact hB.order_trans (hB.meet_mem hEqXY hAx) (hB.meet_mem (hB.meet_mem hAx hE0) hE1)
        (h.memVal_mem ht0y ht1y) hStep1 (h.memVal_congr ht0x ht1x ht0y ht1y)
  | nrel r v =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have htM {m' : ℕ} {t : Semiterm ℒₛₑₜ ξ m'} {e' : Fin m' → V} (he' : ∀ i, e' i ∈ M) :
        t.valm V e' ε ∈ M := by
      cases t with
      | bvar i => exact he' i
      | fvar a => exact hε a
      | func f _ => exact Empty.elim f
    have hEqXY := h.eqVal_mem hx hy
    cases r with
    | eq =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
                 (v 0).valm V (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).valm V (Function.update e k x) ε,
                 (v 1).valm V (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0x ht0y
      have hE1 := h.eqVal_mem ht1x ht1y
      have hAy := h.eqVal_mem ht0y ht1y
      have hAx := h.eqVal_mem ht0x ht1x
      have hRev : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨(v 0).valm V (Function.update e k y) ε,
            (v 1).valm V (Function.update e k y) ε⟩ₖ⟩ₖ,
          eqV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
            (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.order_trans (hB.meet_mem hEqXY hAy) (hB.meet_mem (hB.meet_mem hAy hE0) hE1) hAx _
          (h.eqVal_congr ht0y ht1y ht0x ht1x)
        apply hB.le_meet (hB.meet_mem hAy hE0) hE1 (hB.meet_mem hEqXY hAy)
        · exact hB.le_meet hAy hE0 (hB.meet_mem hEqXY hAy) (hB.meet_le_right hEqXY hAy)
            (hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE0 (hB.meet_le_left hEqXY hAy) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE1 (hB.meet_le_left hEqXY hAy) hLe1
      exact hB.meet_le_compl_of_meet_le hEqXY hAx hAy hRev
    | mem =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
                 (v 0).valm V (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).valm V (Function.update e k x) ε,
                 (v 1).valm V (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0x ht0y
      have hE1 := h.eqVal_mem ht1x ht1y
      have hAy := h.memVal_mem ht0y ht1y
      have hAx := h.memVal_mem ht0x ht1x
      have hRev : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, memV ‘ ⟨(v 0).valm V (Function.update e k y) ε,
            (v 1).valm V (Function.update e k y) ε⟩ₖ⟩ₖ,
          memV ‘ ⟨(v 0).valm V (Function.update e k x) ε,
            (v 1).valm V (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.order_trans (hB.meet_mem hEqXY hAy) (hB.meet_mem (hB.meet_mem hAy hE0) hE1) hAx _
          (h.memVal_congr ht0y ht1y ht0x ht1x)
        apply hB.le_meet (hB.meet_mem hAy hE0) hE1 (hB.meet_mem hEqXY hAy)
        · exact hB.le_meet hAy hE0 (hB.meet_mem hEqXY hAy) (hB.meet_le_right hEqXY hAy)
            (hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE0 (hB.meet_le_left hEqXY hAy) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE1 (hB.meet_le_left hEqXY hAy) hLe1
      exact hB.meet_le_compl_of_meet_le hEqXY hAx hAy hRev
  | and φ ψ ihφ ihψ =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hφx := h.booleanVal_mem hUpdateX hε φ
    have hψx := h.booleanVal_mem hUpdateX hε ψ
    have hφy := h.booleanVal_mem hUpdateY hε φ
    have hψy := h.booleanVal_mem hUpdateY hε ψ
    have hM := hB.meet_mem hEqXY (hB.meet_mem hφx hψx)
    apply hB.le_meet hφy hψy hM
    · exact hB.order_trans hM (hB.meet_mem hEqXY hφx) hφy
        (hB.meet_mono hEqXY hEqXY (hB.meet_mem hφx hψx) hφx (hB.order_refl hEqXY)
          (hB.meet_le_left hφx hψx))
        (ihφ he k)
    · exact hB.order_trans hM (hB.meet_mem hEqXY hψx) hψy
        (hB.meet_mono hEqXY hEqXY (hB.meet_mem hφx hψx) hψx (hB.order_refl hEqXY)
          (hB.meet_le_right hφx hψx))
        (ihψ he k)
  | or φ ψ ihφ ihψ =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hφx := h.booleanVal_mem hUpdateX hε φ
    have hψx := h.booleanVal_mem hUpdateX hε ψ
    have hφy := h.booleanVal_mem hUpdateY hε φ
    have hψy := h.booleanVal_mem hUpdateY hε ψ
    apply (hB.meet_le_iff_le_compl_join hEqXY (hB.join_mem hφx hψx) (hB.join_mem hφy hψy)).mpr
    apply hB.join_le hφx hψx (hB.join_mem (hB.compl_mem hEqXY) (hB.join_mem hφy hψy))
    · apply (hB.meet_le_iff_le_compl_join hEqXY hφx (hB.join_mem hφy hψy)).mp
      exact hB.order_trans (hB.meet_mem hEqXY hφx) hφy (hB.join_mem hφy hψy)
        (ihφ he k) (hB.le_join_left hφy hψy)
    · apply (hB.meet_le_iff_le_compl_join hEqXY hψx (hB.join_mem hφy hψy)).mp
      exact hB.order_trans (hB.meet_mem hEqXY hψx) hψy (hB.join_mem hφy hψy)
        (ihψ he k) (hB.le_join_right hφy hψy)
  | all φ ih =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hMeetX := h.booleanVal_all_isFamilyMeet hUpdateX hε φ
    have hMeetY := h.booleanVal_all_isFamilyMeet hUpdateY hε φ
    apply hMeetY.2.2 _ (hB.meet_mem hEqXY hMeetX.1)
    intro w hw
    have hUpdConsX : (w :> Function.update e k x) = Function.update (w :> e) k.succ x := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hUpdConsY : (w :> Function.update e k y) = Function.update (w :> e) k.succ y := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hφwx := h.booleanVal_mem (e := w :> Function.update e k x)
      (fun i ↦ Fin.cases hw hUpdateX i) hε φ
    have hφwy := h.booleanVal_mem (e := w :> Function.update e k y)
      (fun i ↦ Fin.cases hw hUpdateY i) hε φ
    have hStep := ih (e := w :> e) (fun i ↦ Fin.cases hw he i) k.succ
    rw [← hUpdConsX, ← hUpdConsY] at hStep
    exact hB.order_trans (hB.meet_mem hEqXY hMeetX.1) (hB.meet_mem hEqXY hφwx) hφwy
      (hB.meet_mono hEqXY hEqXY hMeetX.1 hφwx (hB.order_refl hEqXY) (hMeetX.2.1 w hw)) hStep
  | exs φ ih =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hJoinX := h.booleanVal_exs_isFamilyJoin hUpdateX hε φ
    have hJoinY := h.booleanVal_exs_isFamilyJoin hUpdateY hε φ
    apply (hB.meet_le_iff_le_compl_join hEqXY hJoinX.1 hJoinY.1).mpr
    apply hJoinX.2.2 _ (hB.join_mem (hB.compl_mem hEqXY) hJoinY.1)
    intro w hw
    have hUpdConsX : (w :> Function.update e k x) = Function.update (w :> e) k.succ x := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hUpdConsY : (w :> Function.update e k y) = Function.update (w :> e) k.succ y := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hφwx := h.booleanVal_mem (e := w :> Function.update e k x)
      (fun i ↦ Fin.cases hw hUpdateX i) hε φ
    have hφwy := h.booleanVal_mem (e := w :> Function.update e k y)
      (fun i ↦ Fin.cases hw hUpdateY i) hε φ
    have hStep := ih (e := w :> e) (fun i ↦ Fin.cases hw he i) k.succ
    rw [← hUpdConsX, ← hUpdConsY] at hStep
    dsimp only
    apply (hB.meet_le_iff_le_compl_join hEqXY hφwx hJoinY.1).mp
    exact hB.order_trans (hB.meet_mem hEqXY hφwx) hφwy hJoinY.1 hStep (hJoinY.2.1 w hw)

/-- Substitutivity of equality at the head bound variable: `⟦x = y⟧ ⊓ ⟦φ(x, e)⟧ ≤_B ⟦φ(y, e)⟧`. -/
theorem booleanVal_congr_head {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, booleanVal B j m c z o M eqV memV (x :> e) ε φ⟩ₖ,
     booleanVal B j m c z o M eqV memV (y :> e) ε φ⟩ₖ ∈ booleanOrder B m c z := by
  have h1 := h.booleanVal_congr_update (e := x :> e) (fun i ↦ Fin.cases hx he i) hε 0 hx hy φ
  have hUpdX : Function.update (x :> e) 0 x = (x :> e) := by
    funext i; cases i using Fin.cases <;> simp
  have hUpdY : Function.update (x :> e) 0 y = (y :> e) := by
    funext i; cases i using Fin.cases <;> simp
  rwa [hUpdX, hUpdY] at h1

/-- If `eqV ‘ ⟨x, y⟩ₖ = o`, then substituting `y` for `x` at any coordinate preserves the exact
Boolean truth value of every formula `φ`. -/
theorem booleanVal_eq_of_eqVal_eq_one {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (k : Fin n) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hEq : eqV ‘ ⟨x, y⟩ₖ = o)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV (Function.update e k x) ε φ =
      booleanVal B j m c z o M eqV memV (Function.update e k y) ε φ := by
  have hB := h.isBoolean
  have hφx := h.booleanVal_mem (update_mem he k hx) hε φ
  have hφy := h.booleanVal_mem (update_mem he k hy) hε φ
  have hLeXY := h.booleanVal_congr_update he hε k hx hy φ
  rw [hEq, hB.meet_comm hB.one_mem hφx, hB.meet_one hφx] at hLeXY
  have hLeYX := h.booleanVal_congr_update he hε k hy hx φ
  rw [h.eqVal_symm hy hx, hEq, hB.meet_comm hB.one_mem hφy, hB.meet_one hφy] at hLeYX
  exact hB.order_antisymm hφx hφy hLeXY hLeYX

theorem booleanVal_head_eq_of_eqVal_eq_one {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hEq : eqV ‘ ⟨x, y⟩ₖ = o)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV (x :> e) ε φ =
      booleanVal B j m c z o M eqV memV (y :> e) ε φ := by
  have h1 := h.booleanVal_eq_of_eqVal_eq_one (e := x :> e) (fun i ↦ Fin.cases hx he i) hε
    0 hx hy hEq φ
  have hUpdX : Function.update (x :> e) 0 x = (x :> e) := by
    funext i; cases i using Fin.cases <;> simp
  have hUpdY : Function.update (x :> e) 0 y = (y :> e) := by
    funext i; cases i using Fin.cases <;> simp
  rwa [hUpdX, hUpdY] at h1

/-- `eqV ‘ ⟨x, y⟩ₖ = o` behaves as an equivalence relation on `M` with respect to which `memV`
and every formula's Boolean value (and validity `= o`) are invariant. -/
theorem eqVal_eq_one_symm {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hxy : eqV ‘ ⟨x, y⟩ₖ = o) :
    eqV ‘ ⟨y, x⟩ₖ = o := by
  rw [h.eqVal_symm hy hx]; exact hxy

theorem eqVal_eq_one_trans {x y w : V} (hx : x ∈ M) (hy : y ∈ M) (hw : w ∈ M)
    (hxy : eqV ‘ ⟨x, y⟩ₖ = o) (hyw : eqV ‘ ⟨y, w⟩ₖ = o) :
    eqV ‘ ⟨x, w⟩ₖ = o := by
  have hB := h.isBoolean
  have hLe := h.eqVal_trans hx hy hw
  rw [hxy, hyw, hB.meet_self hB.one_mem] at hLe
  exact hB.eq_one_of_one_le (h.eqVal_mem hx hw) hLe

theorem memVal_eq_of_eqVal_eq_one {x y x' y' : V}
    (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) (hy' : y' ∈ M)
    (hxx' : eqV ‘ ⟨x, x'⟩ₖ = o) (hyy' : eqV ‘ ⟨y, y'⟩ₖ = o) :
    memV ‘ ⟨x, y⟩ₖ = memV ‘ ⟨x', y'⟩ₖ := by
  have hB := h.isBoolean
  have h1 := h.memVal_congr hx hy hx' hy'
  rw [h.eqVal_symm hx' hx, h.eqVal_symm hy' hy, hxx', hyy',
    hB.meet_one (h.memVal_mem hx hy), hB.meet_one (h.memVal_mem hx hy)] at h1
  have h2 := h.memVal_congr hx' hy' hx hy
  rw [hxx', hyy', hB.meet_one (h.memVal_mem hx' hy'), hB.meet_one (h.memVal_mem hx' hy')] at h2
  exact hB.order_antisymm (h.memVal_mem hx hy) (h.memVal_mem hx' hy') h1 h2

/-! ### Derived Propositional and Predicate Rules -/

theorem booleanVal_modus_ponens {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : booleanVal B j m c z o M eqV memV e ε φ = o)
    (hImp : booleanVal B j m c z o M eqV memV e ε (φ ➝ ψ) = o) :
    booleanVal B j m c z o M eqV memV e ε ψ = o := by
  have hLe := (h.booleanVal_imp_eq_one_iff he hε φ ψ).mp hImp
  rw [hφ] at hLe
  exact h.isBoolean.eq_one_of_one_le (h.booleanVal_mem he hε ψ) hLe

theorem booleanVal_imp_trans {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ ψ χ : Semiformula ℒₛₑₜ ξ n}
    (h1 : booleanVal B j m c z o M eqV memV e ε (φ ➝ ψ) = o)
    (h2 : booleanVal B j m c z o M eqV memV e ε (ψ ➝ χ) = o) :
    booleanVal B j m c z o M eqV memV e ε (φ ➝ χ) = o := by
  rw [h.booleanVal_imp_eq_one_iff he hε φ χ]
  exact h.isBoolean.order_trans (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)
    (h.booleanVal_mem he hε χ)
    ((h.booleanVal_imp_eq_one_iff he hε φ ψ).mp h1)
    ((h.booleanVal_imp_eq_one_iff he hε ψ χ).mp h2)

theorem booleanVal_exs_eq_one_of_inst {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} {x : V} (hx : x ∈ M)
    (hInst : booleanVal B j m c z o M eqV memV (x :> e) ε φ = o) :
    booleanVal B j m c z o M eqV memV e ε (∃⁰ φ) = o := by
  have hLe := h.booleanVal_inst_le_exs he hε φ hx
  rw [hInst] at hLe
  exact h.isBoolean.eq_one_of_one_le (h.booleanVal_mem he hε (∃⁰ φ)) hLe

theorem booleanVal_all_elim {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hAll : booleanVal B j m c z o M eqV memV e ε (∀⁰ φ) = o) {x : V} (hx : x ∈ M) :
    booleanVal B j m c z o M eqV memV (x :> e) ε φ = o :=
  (h.booleanVal_all_eq_one_iff he hε φ).mp hAll x hx

theorem booleanVal_not_not {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (∼∼φ) =
      booleanVal B j m c z o M eqV memV e ε φ := by
  rw [h.booleanVal_neg he hε (∼φ), h.booleanVal_neg he hε φ,
    h.isBoolean.compl_involutive (h.booleanVal_mem he hε φ)]

end IsBooleanValuedStructureOn

end LO.FirstOrder.SetTheory
