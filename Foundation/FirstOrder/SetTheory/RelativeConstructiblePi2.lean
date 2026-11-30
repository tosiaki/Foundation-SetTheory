module

public import Foundation.FirstOrder.SetTheory.RelativeConstructiblePi2Components
public import Foundation.FirstOrder.SetTheory.SetLanguageWithPred
public import Foundation.FirstOrder.SetTheory.RelativeDefinablePowerSet
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthCertificateCorrectness

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Strict `Π₂` Characterization of Limit Stages `L_δ[A]` in `ℒₛₑₜP`

This file constructs a single sentence `relativeConstructibleLimitSentence : Sentence ℒₛₑₜP`
in strict `Π₂` normal form (`IsPredLevyNormal 𝚷 2`, i.e., `∀⁰ ∃⁰ φ` with `φ` membership-bounded
in `ℒₛₑₜP`) such that for every nonempty transitive set `M` in a model of `ZF`:
`setWithPredModelsSentence M A relativeConstructibleLimitSentence ↔ ∃ δ, IsLimitOrdinal δ ∧ M = L_δ[A]`.

Both `δ = ω` (where `L_ω[A] = V_ω` and `ω ∉ M`) and limit ordinals `δ > ω` (where `ω ∈ M`) are
handled uniformly without ambient choice or external standardness of `ω`. -/

/-- Lift a pure `ℒₛₑₜ`-semisentence into `ℒₛₑₜP`. -/
def liftSetPred {k : ℕ} (φ : Semisentence ℒₛₑₜ k) : Semisentence ℒₛₑₜP k :=
  Semiformula.lMap toSetPred φ

theorem liftSetPred_bounded {k : ℕ} {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ) :
    IsPredMembershipBounded (liftSetPred φ) :=
  hφ.lMap_toSetPred

/-- Bounded Kuratowski pair unpacking in `ℒₛₑₜP`:
`predUnpackKPair p φ` asserts `∃ a b, p = ⟨a, b⟩ₖ ∧ φ(a, b, ...)` using only membership-bounded
quantifiers (`s₁ ∈ p`, `a ∈ s₁`, `s₂ ∈ p`, `b ∈ s₂`). Inside `φ`, `#0 = a`, `#1 = b`, and
`#(i + 2)` refers to outer variable `#i`. -/
def predUnpackKPair {ξ : Type*} {n : ℕ} (p : Semiterm ℒₛₑₜP ξ n)
    (φ : Semiformula ℒₛₑₜP ξ (n + 2)) : Semiformula ℒₛₑₜP ξ n :=
  let p₁ : Semiterm ℒₛₑₜP ξ (n + 1) := Rew.bShift p
  let p₂ : Semiterm ℒₛₑₜP ξ (n + 2) := Rew.bShift p₁
  let p₃ : Semiterm ℒₛₑₜP ξ (n + 3) := Rew.bShift p₂
  let p₄ : Semiterm ℒₛₑₜP ξ (n + 4) := Rew.bShift p₃
  predMembershipBex p
    (predMembershipBex #0
      (predMembershipBex p₂
        (predMembershipBex #0
          (Semiformula.lMap toSetPred
              (boundedKPairGraph (forgetPredTerm p₄) #2 #0) ⋏
            φ.subst (Fin.cons #2 (Fin.cons #0 (fun i : Fin n ↦ #(i.succ.succ.succ.succ))))))))

theorem predUnpackKPair_bounded {ξ : Type*} {n : ℕ} (p : Semiterm ℒₛₑₜP ξ n)
    {φ : Semiformula ℒₛₑₜP ξ (n + 2)} (hφ : IsPredMembershipBounded φ) :
    IsPredMembershipBounded (predUnpackKPair p φ) :=
  .bex _ (.bex _ (.bex _ (.bex _
    (.and (boundedKPairGraph_membershipBounded _ _ _).lMap_toSetPred (hφ.subst _)))))

/-- Bounded `ℒₛₑₜP`-check that `I = A ∩ M`. Argument order: `(I, M) = (#0, #1)`. -/
def boundedPredInterGraph : Semisentence ℒₛₑₜP 2 :=
  predMembershipBall #0
    (.rel (Sum.inl Language.Set.Rel.mem) ![#0, #2] ⋏ .rel setPredRel ![#0]) ⋏
  predMembershipBall #1
    (.rel setPredRel ![#0] ➝ .rel (Sum.inl Language.Set.Rel.mem) ![#0, #1])

theorem boundedPredInterGraph_bounded : IsPredMembershipBounded boundedPredInterGraph :=
  .and (.ball #0 (.and (.rel _ _) (.rel _ _)))
    (.ball #1 ((IsPredMembershipBounded.rel _ _).imp (.rel _ _)))

/-- Bounded `ℒₛₑₜP`-check certifying that `D = Def_A(M)` via the unique certificate
`cert = ⟨A ∩ M, ⟨insert (A ∩ M) M, ⟨T, ⟨W, H⟩ₖ⟩ₖ⟩ₖ⟩ₖ`.
Argument order: `(w, U, F, M, D, cert) = (#0, #1, #2, #3, #4, #5)`. -/
def boundedRelDefStepCert : Semisentence ℒₛₑₜP 6 :=
  predUnpackKPair #5
    (predUnpackKPair #1
      (predUnpackKPair #1
        (predUnpackKPair #1
          (boundedPredInterGraph.subst ![#6, #11] ⋏
            (liftSetPred (boundedInsertGraph #4 #6 #11) ⋏
              ((liftSetPred boundedFullAssignments).subst ![#8, #4, #2] ⋏
                (predMembershipBex #9
                  (liftSetPred (boundedNumeralGraph 0 #0) ⋏
                    (liftSetPred boundedNativeAssignmentTruthFamilyCertificate).subst
                      ![#5, #11, #10, #3, #1, #2, #0]) ⋏
                  (liftSetPred (boundedRangeGraph #0 #1) ⋏
                    (liftSetPred boundedDefFromTruthFamily).subst
                      ![#8, #9, #10, #11, #4, #2, #0, #1, #12]))))))))

theorem boundedRelDefStepCert_bounded : IsPredMembershipBounded boundedRelDefStepCert :=
  predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
    (predUnpackKPair_bounded _
      (.and (boundedPredInterGraph_bounded.subst _)
        (.and (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))
          (.and ((liftSetPred_bounded boundedFullAssignments_membershipBounded).subst _)
            (.and (.bex #9 (.and (liftSetPred_bounded (boundedNumeralGraph_membershipBounded _ _))
                ((liftSetPred_bounded
                  boundedNativeAssignmentTruthFamilyCertificate_membershipBounded).subst _)))
              (.and (liftSetPred_bounded (boundedRangeGraph_membershipBounded _ _))
                ((liftSetPred_bounded boundedDefFromTruthFamily_membershipBounded).subst _)))))))))

/-- Bounded `ℒₛₑₜP`-check for a single row `(β, X, cert)` of a canonical relative
constructible history `h` on `sα`.
Argument order: `(w, U, F, sα, h, β, X, cert) = (#0, #1, #2, #3, #4, #5, #6, #7)`. -/
def boundedRelHistoryRow : Semisentence ℒₛₑₜP 8 :=
  .rel (Sum.inl Language.Set.Rel.mem) ![#5, #3] ⋏
    (((predMembershipBall #5 ⊥) ➝
        (predMembershipBall #6 ⊥ ⋏ predMembershipBall #7 ⊥)) ⋏
      (predMembershipBall #5
        (liftSetPred (boundedInsertGraph #6 #0 #0) ➝
          predMembershipBex #5
            (predUnpackKPair #0
              (predUnpackKPair #1
                (.rel (Sum.inl Language.Set.Rel.eq) ![#2, #5] ⋏
                  boundedRelDefStepCert.subst ![#6, #7, #8, #0, #12, #13])))) ⋏
        ((predMembershipBex #5 ⊤ ⋏
            ∼ predMembershipBex #5 (liftSetPred (boundedInsertGraph #6 #0 #0))) ➝
          (predMembershipBall #7 ⊥ ⋏
            (predMembershipBall #6
              (predMembershipBex #5
                (predUnpackKPair #0
                  (predUnpackKPair #1
                    (.rel (Sum.inl Language.Set.Rel.mem) ![#2, #11] ⋏
                      .rel (Sum.inl Language.Set.Rel.mem) ![#5, #0])))) ⋏
              predMembershipBall #4
                (predUnpackKPair #0
                  (predUnpackKPair #1
                    (.rel (Sum.inl Language.Set.Rel.mem) ![#2, #10] ➝
                      predMembershipBall #0
                        (.rel (Sum.inl Language.Set.Rel.mem) ![#0, #12])))))))))

theorem boundedRelHistoryRow_bounded : IsPredMembershipBounded boundedRelHistoryRow :=
  .and (.rel _ _)
    (.and ((IsPredMembershipBounded.ball #5 .falsum).imp
        (.and (.ball #6 .falsum) (.ball #7 .falsum)))
      (.and (.ball #5 ((liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _)).imp
          (.bex #5 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
            (.and (.rel _ _) (boundedRelDefStepCert_bounded.subst _)))))))
        ((IsPredMembershipBounded.and (.bex #5 .verum)
            (.neg (.bex #5 (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))))).imp
          (.and (.ball #7 .falsum)
            (.and (.ball #6 (.bex #5 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
                (.and (.rel _ _) (.rel _ _))))))
              (.ball #4 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
                ((IsPredMembershipBounded.rel _ _).imp (.ball #0 (.rel _ _)))))))))))

/-- Bounded `ℒₛₑₜP`-check certifying that `α` is an ordinal, `sα = succ α`, `Y = L_α[A]`,
and `h` is the unique certified history `canonicalRelHistory A α`.
Argument order: `(w, U, F, α, sα, Y, h) = (#0, #1, #2, #3, #4, #5, #6)`. -/
def boundedRelHistoryCert : Semisentence ℒₛₑₜP 7 :=
  liftSetPred (IsOrdinal.dfn.subst ![#3]) ⋏
    (liftSetPred (boundedInsertGraph #4 #3 #3) ⋏
      (predMembershipBall #6
        (predUnpackKPair #0
          (predUnpackKPair #1
            (boundedRelHistoryRow.subst ![#5, #6, #7, #9, #11, #2, #0, #1] ⋏
              predMembershipBall #11
                (predUnpackKPair #0
                  (.rel (Sum.inl Language.Set.Rel.eq) ![#0, #5] ➝
                    .rel (Sum.inl Language.Set.Rel.eq) ![#1, #6]))))) ⋏
        (predMembershipBall #4
          (predMembershipBex #7
            (predUnpackKPair #0 (.rel (Sum.inl Language.Set.Rel.eq) ![#0, #3]))) ⋏
          predMembershipBex #6
            (predUnpackKPair #0
              (predUnpackKPair #1
                (.rel (Sum.inl Language.Set.Rel.eq) ![#2, #8] ⋏
                  .rel (Sum.inl Language.Set.Rel.eq) ![#0, #10]))))))

theorem boundedRelHistoryCert_bounded : IsPredMembershipBounded boundedRelHistoryCert :=
  .and (liftSetPred_bounded (isOrdinal_membershipBounded.subst _))
    (.and (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))
      (.and (.ball #6 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
          (.and (boundedRelHistoryRow_bounded.subst _)
            (.ball #11 (predUnpackKPair_bounded _
              ((IsPredMembershipBounded.rel _ _).imp (.rel _ _))))))))
        (.and (.ball #4 (.bex #7 (predUnpackKPair_bounded _ (.rel _ _))))
          (.bex #6 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
            (.and (.rel _ _) (.rel _ _))))))))

/-- First `Δ₀` disjunct of the `Π₂` limit-stage characterization (handles `V_ω = L_ω[A]`).
Argument order: `(y, v) = (#0, #1)`. -/
def relativeConstructibleLimitBody1 : Semisentence ℒₛₑₜP 2 :=
  predUnpackKPair #0
    (predUnpackKPair #1
      ((liftSetPred boundedCumulativeFiniteChain).subst ![#2, #0, #1] ⋏
        predMembershipBex #2
          (predMembershipBex #3
            (liftSetPred (boundedInsertGraph #0 #1 #1) ⋏
              predMembershipBex #2
                (liftSetPred (boundedPairMemGraph #4 #2 #0) ⋏
                  .rel (Sum.inl Language.Set.Rel.mem) ![#8, #0])))))

theorem relativeConstructibleLimitBody1_bounded :
    IsPredMembershipBounded relativeConstructibleLimitBody1 :=
  predUnpackKPair_bounded _ (predUnpackKPair_bounded _
    (.and ((liftSetPred_bounded boundedCumulativeFiniteChain_membershipBounded).subst _)
      (.bex #2 (.bex #3 (.and (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))
        (.bex #2 (.and (liftSetPred_bounded (boundedPairMemGraph_membershipBounded _ _ _))
          (.rel _ _))))))))

/-- Second `Δ₀` disjunct of the `Π₂` limit-stage characterization (handles all limits `δ > ω`).
Argument order: `(y, v) = (#0, #1)`. -/
def relativeConstructibleLimitBody2 : Semisentence ℒₛₑₜP 2 :=
  predUnpackKPair #0
    (predUnpackKPair #0
      (predUnpackKPair #1
        (predUnpackKPair #5
          (predUnpackKPair #0
            (predUnpackKPair #1
              (predUnpackKPair #1
                (predUnpackKPair #7
                  (predUnpackKPair #1
                    ((liftSetPred boundedOmega).subst ![#14] ⋏
                      ((liftSetPred boundedVOmega).subst ![#14, #12] ⋏
                        ((liftSetPred boundedAllClosedFormulas).subst ![#14, #12, #13] ⋏
                          (boundedRelHistoryCert.subst ![#14, #12, #13, #8, #6, #4, #5] ⋏
                            (.rel (Sum.inl Language.Set.Rel.mem) ![#19, #4] ⋏
                              (liftSetPred (IsOrdinal.dfn.subst ![#19]) ➝
                                boundedRelHistoryCert.subst
                                  ![#14, #12, #13, #19, #2, #0, #1]))))))))))))))

theorem relativeConstructibleLimitBody2_bounded :
    IsPredMembershipBounded relativeConstructibleLimitBody2 :=
  predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
    (predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
      (predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
        (.and ((liftSetPred_bounded boundedOmega_membershipBounded).subst _)
          (.and ((liftSetPred_bounded boundedVOmega_membershipBounded).subst _)
            (.and ((liftSetPred_bounded boundedAllClosedFormulas_membershipBounded).subst _)
              (.and (boundedRelHistoryCert_bounded.subst _)
                (.and (.rel _ _)
                  ((liftSetPred_bounded (isOrdinal_membershipBounded.subst _)).imp
                    (boundedRelHistoryCert_bounded.subst _)))))))))))))))

/-- The strict `Π₂` sentence in `ℒₛₑₜP` characterizing nonempty transitive limit stages
`L_δ[A]` (`∀ v, ∃ y, θ₁(y, v) ∨ θ₂(y, v)`). -/
def relativeConstructibleLimitSentence : Sentence ℒₛₑₜP :=
  ∀⁰ ∃⁰ (relativeConstructibleLimitBody1 ⋎ relativeConstructibleLimitBody2)

/-- `relativeConstructibleLimitSentence` is strictly in `Π₂` normal form (`∀⁰ ∃⁰ Δ₀`). -/
theorem relativeConstructibleLimitSentence_pi2 :
    IsPredLevyNormal 𝚷 2 relativeConstructibleLimitSentence :=
  .pi (.sigma (.bounded 𝚷
    (relativeConstructibleLimitBody1_bounded.or relativeConstructibleLimitBody2_bounded)))

/-! ### Semantic Evaluation, Uniqueness, and Stage Placement -/

section Semantics

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_liftSetPred {k : ℕ} (A : V) (e : Fin k → V)
    (φ : Semisentence ℒₛₑₜ k) :
    evalAmbientWithPred A e Empty.elim (liftSetPred φ) ↔ V ⊧/e φ :=
  evalAmbientWithPred_lMap A e Empty.elim φ

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_subst {ξ : Type*} {n m : ℕ} (A : V) (e : Fin m → V)
    (ε : ξ → V) (v : Fin n → Semiterm ℒₛₑₜP ξ m) (φ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ.subst v) ↔
      evalAmbientWithPred A (fun i ↦ Semiterm.val (setWithPredStructure A) e ε (v i)) ε φ := by
  simp [evalAmbientWithPred, Semiformula.eval_substs]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_and {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ ⋏ ψ) ↔
      evalAmbientWithPred A e ε φ ∧ evalAmbientWithPred A e ε ψ := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_or {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ ⋎ ψ) ↔
      evalAmbientWithPred A e ε φ ∨ evalAmbientWithPred A e ε ψ := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_neg {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (∼ φ) ↔ ¬ evalAmbientWithPred A e ε φ := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_imp {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ ➝ ψ) ↔
      (evalAmbientWithPred A e ε φ → evalAmbientWithPred A e ε ψ) := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_verum {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalAmbientWithPred A e ε ⊤ ↔ True := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_falsum {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalAmbientWithPred A e ε ⊥ ↔ False := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_rel_eq {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V)
    (ε : ξ → V) (t u : Semiterm ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (.rel (Sum.inl Language.Set.Rel.eq) ![t, u]) ↔
      Semiterm.val (setWithPredStructure A) e ε t =
        Semiterm.val (setWithPredStructure A) e ε u := Iff.rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_rel_mem {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V)
    (ε : ξ → V) (t u : Semiterm ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (.rel (Sum.inl Language.Set.Rel.mem) ![t, u]) ↔
      Semiterm.val (setWithPredStructure A) e ε t ∈
        Semiterm.val (setWithPredStructure A) e ε u := Iff.rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_rel_pred {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V)
    (ε : ξ → V) (t : Semiterm ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (.rel setPredRel ![t]) ↔
      Semiterm.val (setWithPredStructure A) e ε t ∈ A := Iff.rfl

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_predUnpackKPair {ξ : Type*} {n : ℕ} (A : V)
    (e : Fin n → V) (ε : ξ → V) (p : Semiterm ℒₛₑₜP ξ n)
    (φ : Semiformula ℒₛₑₜP ξ (n + 2)) :
    evalAmbientWithPred A e ε (predUnpackKPair p φ) ↔
      ∃ a b : V, Semiterm.val (setWithPredStructure A) e ε p = ⟨a, b⟩ₖ ∧
        evalAmbientWithPred A (a :> b :> e) ε φ := by
  let pv := Semiterm.val (setWithPredStructure A) e ε p
  have hShift4 (s₁ a s₂ b : V) :
      Semiterm.val (standardStructure V) (b :> s₂ :> a :> s₁ :> e) ε
        (forgetPredTerm (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p))))) = pv := by
    change (forgetPredTerm (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p))))).valm V
      (b :> s₂ :> a :> s₁ :> e) ε = pv
    rw [← predTerm_val_eq_forget A]
    simp [pv, Semiterm.val_bShift]
  have hEnv (s₁ a s₂ b : V) :
      (fun i : Fin (n + 2) ↦
        Semiterm.val (setWithPredStructure A) (b :> s₂ :> a :> s₁ :> e) ε
          ((Fin.cons #2 (Fin.cons #0 (fun j : Fin n ↦ #(j.succ.succ.succ.succ))) :
            Fin (n + 2) → Semiterm ℒₛₑₜP ξ (n + 4)) i)) =
        (a :> b :> e) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
  simp only [predUnpackKPair, evalAmbientWithPred_predMembershipBex, evalAmbientWithPred_and,
    evalAmbientWithPred_lMap, eval_boundedKPairGraph_iff, evalAmbientWithPred_subst,
    Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero, hShift4, hEnv]
  constructor
  · rintro ⟨_, _, a, _, _, _, b, _, hEq, hφ⟩
    exact ⟨a, b, hEq, hφ⟩
  · rintro ⟨a, b, hEq, hφ⟩
    refine ⟨{a}, ?_, a, mem_singleton_iff.mpr rfl, {a, b}, ?_, b, ?_, hEq, hφ⟩
    · rw [hEq]
      simp [SetTheory.kpair]
    · rw [hEq]
      simp [SetTheory.kpair]
    · simp [pair_eq_doubleton]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem evalAmbientWithPred_boundedPredInterGraph_iff (A I M : V) :
    evalAmbientWithPred A ![I, M] Empty.elim boundedPredInterGraph ↔ I = A ∩ M := by
  simp only [boundedPredInterGraph, evalAmbientWithPred_and,
    evalAmbientWithPred_predMembershipBall, evalAmbientWithPred_imp,
    evalAmbientWithPred_rel_mem, evalAmbientWithPred_rel_pred,
    Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ x ∈ I, x ∈ M ∧ x ∈ A) ∧ (∀ x ∈ M, x ∈ A → x ∈ I) ↔ I = A ∩ M
  constructor
  · rintro ⟨h1, h2⟩
    apply mem_ext; intro x
    rw [mem_inter_iff]
    exact ⟨fun hxI ↦ ⟨(h1 x hxI).2, (h1 x hxI).1⟩, fun ⟨hxA, hxM⟩ ↦ h2 x hxM hxA⟩
  · rintro rfl
    exact ⟨fun x hx ↦ ⟨(mem_inter_iff.mp hx).2, (mem_inter_iff.mp hx).1⟩,
      fun x hxM hxA ↦ mem_inter_iff.mpr ⟨hxA, hxM⟩⟩

/-- Canonical step certificate witnessing `D = Def_A(M)`. -/
noncomputable def canonicalRelDefStepCert (A M : V) : V :=
  let I := A ∩ M
  let N := insert I M
  let T := internalFiniteAssignments N
  let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
  let W := range H
  ⟨I, ⟨N, ⟨T, ⟨W, H⟩ₖ⟩ₖ⟩ₖ⟩ₖ

theorem allClosedInternalFormulas_isSupportedCertificate :
    IsSupportedInternalSetFormulaCertificate (∅ : V) (allClosedInternalFormulas V)
      (cumulativeHierarchy (ω : V)) := by
  have h := (eval_boundedAllClosedFormulas_iff (V := V) (allClosedInternalFormulas V)).mpr rfl
  simp only [boundedAllClosedFormulas, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_membershipBex, eval_boundedNumeralGraph_iff,
    Semiformula.eval_substs] at h
  obtain ⟨e, _, he0, hCert⟩ := h.1
  have heEq : e = (0 : V) := by simpa using he0
  subst heEq
  have hSub : (fun i : Fin 3 ↦
      Semiterm.val (standardStructure V) ![(0 : V), (ω : V), cumulativeHierarchy (ω : V),
        allClosedInternalFormulas V] Empty.elim (![#0, #3, #2] i)) =
        ![(0 : V), allClosedInternalFormulas V, cumulativeHierarchy (ω : V)] := by
    funext i; fin_cases i <;> rfl
  rw [hSub] at hCert
  simpa [zero_def] using (eval_boundedInternalSetFormulaCertificate_iff _).mp hCert

theorem evalAmbientWithPred_boundedRelDefStepCert_iff (A M D cert : V) :
    evalAmbientWithPred A
        ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, D, cert]
        Empty.elim boundedRelDefStepCert ↔
      D = relativeDefinablePowerSet A M ∧ cert = canonicalRelDefStepCert A M := by
  have hSubInter (W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 2 ↦ Semiterm.val (setWithPredStructure A)
        ![W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim (![#6, #11] i)) =
          ![I, M] := by
    funext i; fin_cases i <;> rfl
  have hSubAssign (W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 3 ↦ Semiterm.val (setWithPredStructure A)
        ![W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim (![#8, #4, #2] i)) =
          ![(ω : V), N, T] := by
    funext i; fin_cases i <;> rfl
  have hSubCert (z W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 7 ↦ Semiterm.val (setWithPredStructure A)
        ![z, W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim
          (![#5, #11, #10, #3, #1, #2, #0] i)) =
          ![N, allClosedInternalFormulas V, cumulativeHierarchy (ω : V), T, W, H, z] := by
    funext i; fin_cases i <;> rfl
  have hSubDef (W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 9 ↦ Semiterm.val (setWithPredStructure A)
        ![W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim
          (![#8, #9, #10, #11, #4, #2, #0, #1, #12] i)) =
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, N, T, W, H, D] := by
    funext i; fin_cases i <;> rfl
  have hInsEq (I : V) : insert I M = M ∪ ({I} : V) := by
    apply mem_ext; intro x
    rw [mem_insert, mem_union_iff, mem_singleton_iff, or_comm]
  have hRaw :
      evalAmbientWithPred A
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, D, cert]
          Empty.elim boundedRelDefStepCert ↔
        ∃ I p₁, cert = ⟨I, p₁⟩ₖ ∧ ∃ N p₂, p₁ = ⟨N, p₂⟩ₖ ∧ ∃ T p₃, p₂ = ⟨T, p₃⟩ₖ ∧
        ∃ W H, p₃ = ⟨W, H⟩ₖ ∧ I = A ∩ M ∧ N = insert I M ∧
        T = internalFiniteAssignments N ∧
        (∃ z ∈ cumulativeHierarchy (ω : V), z = (0 : V) ∧
          IsNativeAssignmentTruthFamilyCertificate N (allClosedInternalFormulas V)
            (cumulativeHierarchy (ω : V)) T W H z) ∧
        W = range H ∧
        V ⊧/![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
          M, N, T, W, H, D] boundedDefFromTruthFamily := by
    simp [boundedRelDefStepCert, hSubInter, hSubAssign, hSubCert, hSubDef,
      evalAmbientWithPred_boundedPredInterGraph_iff, eval_boundedInsertGraph_iff,
      eval_boundedFullAssignments_iff, eval_boundedNumeralGraph_iff,
      eval_boundedNativeAssignmentTruthFamilyCertificate_iff, eval_boundedRangeGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨I, p₁, hcert, N, p₂, hp₁, T, p₃, hp₂, W, H, hp₃, rfl, rfl, rfl,
      ⟨z, _, rfl, hTruthCert⟩, hWEq, hDef⟩
    have hHEq : H = nativeAssignmentTruthFamily (insert (A ∩ M) M)
        (allClosedInternalFormulas V) :=
      hTruthCert.eq_actualFamily_of_full_pool
    have hMN : M ⊆ insert (A ∩ M) M := fun x hx ↦ mem_insert.mpr (Or.inr hx)
    have hDMem := (eval_boundedDefFromTruthFamily_iff hMN hHEq hWEq).mp hDef
    have hDEq : D = relativeDefinablePowerSet A M := by
      apply mem_ext; intro B
      rw [hDMem, relativeDefinablePowerSet, mem_sep_iff, hInsEq]
    refine ⟨hDEq, ?_⟩
    subst hHEq; subst hWEq; subst hp₃; subst hp₂; subst hp₁; exact hcert
  · rintro ⟨rfl, rfl⟩
    let I := A ∩ M
    let N := insert I M
    let T := internalFiniteAssignments N
    let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
    let W := range H
    refine ⟨I, ⟨N, ⟨T, ⟨W, H⟩ₖ⟩ₖ⟩ₖ, rfl, N, ⟨T, ⟨W, H⟩ₖ⟩ₖ, rfl, T, ⟨W, H⟩ₖ, rfl, W, H, rfl,
      rfl, rfl, rfl, ?_, rfl, ?_⟩
    · refine ⟨(0 : V), by simpa [zero_def] using (isLimitOrdinal_omega (V := V)).empty_mem_cumulativeHierarchy,
        rfl, ?_⟩
      simpa [zero_def] using nativeAssignmentTruthFamily_satisfies_certificate (A := N)
        (allClosedInternalFormulas_isSupportedCertificate (V := V))
    · have hMN : M ⊆ N := fun x hx ↦ mem_insert.mpr (Or.inr hx)
      apply (eval_boundedDefFromTruthFamily_iff hMN rfl rfl).mpr
      intro B
      simp only [relativeDefinablePowerSet, mem_sep_iff, N, I, hInsEq]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem ordinal_succ_inj {γ δ : V} (hγ : IsOrdinal γ) (hδ : IsOrdinal δ)
    (hEq : succ γ = succ δ) : γ = δ := by
  have h1 : γ ∈ succ δ := hEq ▸ mem_succ_self γ
  have h2 : δ ∈ succ γ := hEq.symm ▸ mem_succ_self δ
  rcases mem_succ_iff.mp h1 with rfl | hγδ
  · rfl
  · rcases mem_succ_iff.mp h2 with rfl | hδγ
    · rfl
    · exact (mem_irrefl γ (hγ.transitive δ hδγ γ hγδ)).elim

/-- Row payload of the canonical relative constructible history at ordinal `β`:
`⟨L_β[A], cert⟩ₖ`, with `cert = canonicalRelDefStepCert A (L_γ[A])` at successors `β = succ γ`
and `cert = ∅` at `0` and limit ordinals. -/
noncomputable def canonicalRelHistoryValue (A β : V) : V :=
  open Classical in
  ⟨relativeConstructibleHierarchy A β,
    if h : ∃ γ : V, IsOrdinal γ ∧ β = succ γ then
      canonicalRelDefStepCert A (relativeConstructibleHierarchy A (Classical.choose h))
    else ∅⟩ₖ

theorem canonicalRelHistoryValue_zero (A : V) :
    canonicalRelHistoryValue A (0 : V) = ⟨∅, ∅⟩ₖ := by
  have hNot : ¬ ∃ γ : V, IsOrdinal γ ∧ (0 : V) = succ γ := by
    rintro ⟨γ, _, hEq⟩
    have hMem : γ ∈ (∅ : V) := by rw [← zero_def, hEq]; exact mem_succ_self γ
    exact not_mem_empty hMem
  simp [canonicalRelHistoryValue, hNot, relativeConstructibleHierarchy_zero]

theorem canonicalRelHistoryValue_succ (A : V) {γ : V} (hγ : IsOrdinal γ) :
    canonicalRelHistoryValue A (succ γ) =
      ⟨relativeConstructibleHierarchy A (succ γ),
        canonicalRelDefStepCert A (relativeConstructibleHierarchy A γ)⟩ₖ := by
  have hEx : ∃ δ : V, IsOrdinal δ ∧ succ γ = succ δ := ⟨γ, hγ, rfl⟩
  have hChoose : Classical.choose hEx = γ :=
    ordinal_succ_inj (Classical.choose_spec hEx).1 hγ (Classical.choose_spec hEx).2.symm
  simp [canonicalRelHistoryValue, hEx, hChoose]

theorem canonicalRelHistoryValue_limit (A : V) {lam : V} (hlam : IsLimitOrdinal lam) :
    canonicalRelHistoryValue A lam = ⟨relativeConstructibleHierarchy A lam, ∅⟩ₖ := by
  have hNot : ¬ ∃ γ : V, IsOrdinal γ ∧ lam = succ γ := by
    rintro ⟨γ, _, hEq⟩
    exact hlam.2.2 ⟨γ, hEq⟩
  simp [canonicalRelHistoryValue, hNot]

instance canonicalRelHistoryValue.definable (A : V) :
    ℒₛₑₜ-function₁[V] (canonicalRelHistoryValue A) := by
  have hEq : (fun y β : V ↦ y = canonicalRelHistoryValue A β) =
      (fun y β : V ↦
        (∃ γ, IsOrdinal γ ∧ β = succ γ ∧
          y = ⟨relativeConstructibleHierarchy A β,
            canonicalRelDefStepCert A (relativeConstructibleHierarchy A γ)⟩ₖ) ∨
        ((¬ ∃ γ, IsOrdinal γ ∧ β = succ γ) ∧
          y = ⟨relativeConstructibleHierarchy A β, ∅⟩ₖ)) := by
    funext y β
    apply propext
    by_cases h : ∃ γ : V, IsOrdinal γ ∧ β = succ γ
    · obtain ⟨γ, hγ, rfl⟩ := h
      rw [canonicalRelHistoryValue_succ A hγ]
      constructor
      · intro hy; exact Or.inl ⟨γ, hγ, rfl, hy⟩
      · rintro (⟨δ, hδ, hEqS, hy⟩ | ⟨hNot, _⟩)
        · have hγδ := ordinal_succ_inj hγ hδ hEqS
          rw [← hγδ] at hy
          exact hy
        · exact (hNot ⟨γ, hγ, rfl⟩).elim
    · unfold canonicalRelHistoryValue
      rw [dif_neg h]
      constructor
      · intro hy; exact Or.inr ⟨h, hy⟩
      · rintro (⟨δ, hδ, hEqS, _⟩ | ⟨_, hy⟩)
        · exact (h ⟨δ, hδ, hEqS⟩).elim
        · exact hy
  have hCertDef : ℒₛₑₜ-function₁[V] (canonicalRelDefStepCert A) := by
    unfold canonicalRelDefStepCert
    definability
  show ℒₛₑₜ-relation[V] (fun y β : V ↦ y = canonicalRelHistoryValue A β)
  rw [hEq]
  definability

/-- Canonical certified history of `L_β[A]` for all `β ≤ α`. -/
noncomputable def canonicalRelHistory (A α : V) : V :=
  classFunctionRestriction (canonicalRelHistoryValue A)
    (canonicalRelHistoryValue.definable A) (succ α)

theorem mem_canonicalRelHistory {A α p : V} :
    p ∈ canonicalRelHistory A α ↔
      ∃ β ∈ succ α, p = ⟨β, canonicalRelHistoryValue A β⟩ₖ :=
  mem_classFunctionRestriction

theorem kpair_mem_canonicalRelHistory {A α β v : V} :
    ⟨β, v⟩ₖ ∈ canonicalRelHistory A α ↔ β ∈ succ α ∧ v = canonicalRelHistoryValue A β :=
  kpair_mem_classFunctionRestriction

instance canonicalRelHistory.definable (A : V) :
    ℒₛₑₜ-function₁[V] (canonicalRelHistory A) := by
  have hEq : (fun h α : V ↦ h = canonicalRelHistory A α) =
      (fun h α : V ↦ ∀ p, p ∈ h ↔ ∃ β ∈ succ α, p = ⟨β, canonicalRelHistoryValue A β⟩ₖ) := by
    funext h α
    apply propext
    rw [mem_ext_iff]
    simp only [mem_canonicalRelHistory]
  show ℒₛₑₜ-relation[V] (fun h α : V ↦ h = canonicalRelHistory A α)
  rw [hEq]
  definability

private theorem evalAmbientWithPred_boundedRelHistoryRow_iff (A sα h β X cert : V)
    (hRowsPair : ∀ q ∈ h, ∃ γ M c', q = ⟨γ, ⟨M, c'⟩ₖ⟩ₖ) :
    evalAmbientWithPred A
        ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
          sα, h, β, X, cert]
        Empty.elim boundedRelHistoryRow ↔
      β ∈ sα ∧
      (β = ∅ → X = ∅ ∧ cert = ∅) ∧
      (∀ γ ∈ β, β = succ γ →
        ∃ M c', ⟨γ, ⟨M, c'⟩ₖ⟩ₖ ∈ h ∧
          X = relativeDefinablePowerSet A M ∧ cert = canonicalRelDefStepCert A M) ∧
      ((IsNonempty β ∧ ¬ ∃ γ ∈ β, β = succ γ) →
        cert = ∅ ∧
        (∀ x ∈ X, ∃ γ ∈ β, ∃ M c', ⟨γ, ⟨M, c'⟩ₖ⟩ₖ ∈ h ∧ x ∈ M) ∧
        (∀ γ M c', ⟨γ, ⟨M, c'⟩ₖ⟩ₖ ∈ h → γ ∈ β → M ⊆ X)) := by
  have hSubStep (M c' γ' pair' q γ : V) :
      (fun i : Fin 6 ↦ Semiterm.val (setWithPredStructure A)
        ![M, c', γ', pair', q, γ, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, sα, h, β, X, cert] Empty.elim
          (![#6, #7, #8, #0, #12, #13] i)) =
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, X, cert] := by
    funext i; fin_cases i <;> rfl
  have hRaw :
      evalAmbientWithPred A
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
            sα, h, β, X, cert]
          Empty.elim boundedRelHistoryRow ↔
        β ∈ sα ∧
        ((∀ z ∈ β, False) → (∀ z ∈ X, False) ∧ (∀ z ∈ cert, False)) ∧
        (∀ γ ∈ β, β = succ γ →
          ∃ q ∈ h, ∃ γ' pair', q = ⟨γ', pair'⟩ₖ ∧ ∃ M c', pair' = ⟨M, c'⟩ₖ ∧
            γ' = γ ∧ X = relativeDefinablePowerSet A M ∧ cert = canonicalRelDefStepCert A M) ∧
        (((∃ z ∈ β, True) ∧ ¬ ∃ γ ∈ β, β = succ γ) →
          (∀ z ∈ cert, False) ∧
          (∀ x ∈ X, ∃ q ∈ h, ∃ γ pair', q = ⟨γ, pair'⟩ₖ ∧ ∃ M c', pair' = ⟨M, c'⟩ₖ ∧
            γ ∈ β ∧ x ∈ M) ∧
          (∀ q ∈ h, ∃ γ pair', q = ⟨γ, pair'⟩ₖ ∧ ∃ M c', pair' = ⟨M, c'⟩ₖ ∧
            (γ ∈ β → ∀ x ∈ M, x ∈ X))) := by
    simp [boundedRelHistoryRow, eval_boundedInsertGraph_iff, hSubStep,
      evalAmbientWithPred_boundedRelDefStepCert_iff, SetTheory.succ]
  rw [hRaw]
  have hEmptyEq (s : V) : (∀ z ∈ s, False) ↔ s = ∅ := by
    constructor
    · intro h; apply mem_ext; intro z
      exact ⟨fun hz ↦ (h z hz).elim, fun hz ↦ (not_mem_empty hz).elim⟩
    · rintro rfl z hz; exact not_mem_empty hz
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · simp only [hEmptyEq]
  · refine forall₂_congr fun γ _ ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨q, hqh, γ', pair', rfl, M, c', rfl, rfl, hX, hC⟩
      exact ⟨M, c', hqh, hX, hC⟩
    · rintro ⟨M, c', hqh, hX, hC⟩
      exact ⟨⟨γ, ⟨M, c'⟩ₖ⟩ₖ, hqh, γ, ⟨M, c'⟩ₖ, rfl, M, c', rfl, rfl, hX, hC⟩
  · have hNe : (∃ z ∈ β, True) ↔ IsNonempty β :=
      ⟨fun ⟨z, hz, _⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz, trivial⟩⟩
    rw [hNe]
    refine imp_congr_right fun _ ↦ and_congr (hEmptyEq cert) (and_congr ?_ ?_)
    · refine forall₂_congr fun x _ ↦ ?_
      constructor
      · rintro ⟨q, hqh, γ, pair', rfl, M, c', rfl, hγβ, hxM⟩
        exact ⟨γ, hγβ, M, c', hqh, hxM⟩
      · rintro ⟨γ, hγβ, M, c', hqh, hxM⟩
        exact ⟨⟨γ, ⟨M, c'⟩ₖ⟩ₖ, hqh, γ, ⟨M, c'⟩ₖ, rfl, M, c', rfl, hγβ, hxM⟩
    · constructor
      · intro hBack γ M c' hqh hγβ x hxM
        obtain ⟨γ', pair', hEq1, M', c'', hEq2, hImp⟩ := hBack _ hqh
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq1
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq2
        exact hImp hγβ x hxM
      · intro hBack q hqh
        obtain ⟨γ, M, c', rfl⟩ := hRowsPair q hqh
        exact ⟨γ, ⟨M, c'⟩ₖ, rfl, M, c', rfl, fun hγβ x hxM ↦ hBack γ M c' hqh hγβ x hxM⟩

theorem evalAmbientWithPred_boundedRelHistoryCert_iff (A α sα Y h : V) :
    evalAmbientWithPred A
        ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, α, sα, Y, h]
        Empty.elim boundedRelHistoryCert ↔
      IsOrdinal α ∧ sα = succ α ∧ Y = relativeConstructibleHierarchy A α ∧
        h = canonicalRelHistory A α := by
  have hSubRow (X cert β pair p : V) :
      (fun i : Fin 8 ↦ Semiterm.val (setWithPredStructure A)
        ![X, cert, β, pair, p, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
          α, sα, Y, h] Empty.elim
          (![#5, #6, #7, #9, #11, #2, #0, #1] i)) =
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
            sα, h, β, X, cert] := by
    funext i; fin_cases i <;> rfl
  have hRaw :
      evalAmbientWithPred A
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, α, sα, Y, h]
          Empty.elim boundedRelHistoryCert ↔
        IsOrdinal α ∧ sα = succ α ∧
        (∀ p ∈ h, ∃ β pair, p = ⟨β, pair⟩ₖ ∧ ∃ X cert, pair = ⟨X, cert⟩ₖ ∧
          evalAmbientWithPred A
            ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
              sα, h, β, X, cert] Empty.elim boundedRelHistoryRow ∧
          ∀ q ∈ h, ∃ β' pair', q = ⟨β', pair'⟩ₖ ∧ (β' = β → pair' = pair)) ∧
        (∀ β ∈ sα, ∃ p ∈ h, ∃ β' pair, p = ⟨β', pair⟩ₖ ∧ β' = β) ∧
        (∃ p ∈ h, ∃ β pair, p = ⟨β, pair⟩ₖ ∧ ∃ X cert, pair = ⟨X, cert⟩ₖ ∧ β = α ∧ X = Y) := by
    simp [boundedRelHistoryCert, eval_boundedInsertGraph_iff, Semiformula.eval_substs,
      hSubRow, SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨hα, rfl, hRows, hTot, ⟨pY, hpYh, βY, pairY, rfl, XY, certY, rfl, hβYα, hXYY⟩⟩
    subst βY; subst XY
    have hRowsPair : ∀ q ∈ h, ∃ γ M c', q = ⟨γ, ⟨M, c'⟩ₖ⟩ₖ := by
      intro q hq
      obtain ⟨γ, pair', rfl, M, c', rfl, _, _⟩ := hRows q hq
      exact ⟨γ, M, c', rfl⟩
    have hValAgree : ∀ β : Ordinal V, β.val ∈ succ α →
        ∀ X cert, ⟨β.val, ⟨X, cert⟩ₖ⟩ₖ ∈ h →
          ⟨X, cert⟩ₖ = canonicalRelHistoryValue A β.val := by
      apply transfinite_induction
        (P := fun β ↦ β ∈ succ α → ∀ X cert, ⟨β, ⟨X, cert⟩ₖ⟩ₖ ∈ h →
          ⟨X, cert⟩ₖ = canonicalRelHistoryValue A β) (by definability)
      intro β ih hβsα X cert hMem
      obtain ⟨β', pair', hEq1, X', cert', hEq2, hRow, _⟩ := hRows _ hMem
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq1
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq2
      obtain ⟨_, hZero, hSucc, hLim⟩ :=
        (evalAmbientWithPred_boundedRelHistoryRow_iff A (succ α) h β.val X cert hRowsPair).mp hRow
      by_cases h0 : β.val = 0
      · obtain ⟨rfl, rfl⟩ := hZero (by simpa [zero_def] using h0)
        rw [h0, canonicalRelHistoryValue_zero]
      by_cases hS : ∃ γ, β.val = succ γ
      · obtain ⟨γ, hβSucc⟩ := hS
        have hγβ : γ ∈ β.val := hβSucc ▸ mem_succ_self γ
        have hγ : IsOrdinal γ := β.ordinal.of_mem hγβ
        obtain ⟨M, c', hγh, hXEq, hCEq⟩ := hSucc γ hγβ hβSucc
        have hγsα : γ ∈ succ α := hα.succ.transitive β.val hβsα γ hγβ
        have hPrev := ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγβ) hγsα M c' hγh
        have hMEq : M = relativeConstructibleHierarchy A γ := by
          have := (kpair_iff.mp hPrev).1
          simpa [canonicalRelHistoryValue] using this
        rw [hβSucc, canonicalRelHistoryValue_succ A hγ, hXEq, hCEq, hMEq,
          relativeConstructibleHierarchy_succ A hγ]
      · have hLimβ : IsLimitOrdinal β.val := ⟨β.ordinal, h0, hS⟩
        have hNotSucc : ¬ ∃ γ ∈ β.val, β.val = succ γ := by
          rintro ⟨γ, _, hEq⟩; exact hS ⟨γ, hEq⟩
        obtain ⟨rfl, hFwd, hBwd⟩ := hLim
          ⟨ne_empty_iff_isNonempty.mp (by simpa [zero_def] using h0), hNotSucc⟩
        rw [canonicalRelHistoryValue_limit A hLimβ]
        have hXEq : X = relativeConstructibleHierarchy A β.val := by
          apply mem_ext; intro x
          rw [mem_relativeConstructibleHierarchy_limit A hLimβ]
          constructor
          · intro hxX
            obtain ⟨γ, hγβ, M, c', hγh, hxM⟩ := hFwd x hxX
            have hγ : IsOrdinal γ := β.ordinal.of_mem hγβ
            have hγsα := hα.succ.transitive β.val hβsα γ hγβ
            have hPrev := ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγβ) hγsα M c' hγh
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hPrev).1
              simpa [canonicalRelHistoryValue] using this
            exact ⟨γ, hγβ, hMEq ▸ hxM⟩
          · rintro ⟨γ, hγβ, hxγ⟩
            have hγ : IsOrdinal γ := β.ordinal.of_mem hγβ
            have hγsα := hα.succ.transitive β.val hβsα γ hγβ
            obtain ⟨q, hqh, γ', pair', hqEq, hγEq⟩ := hTot γ hγsα
            obtain ⟨γ'', M, c', hEqQ⟩ := hRowsPair _ hqh
            have hγ'' : γ'' = γ := ((kpair_iff.mp (hqEq.symm.trans hEqQ)).1).symm.trans hγEq
            have hMhq : (⟨γ, ⟨M, c'⟩ₖ⟩ₖ : V) ∈ h := by rwa [← hγ'', ← hEqQ]
            have hPrev := ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγβ) hγsα M c' hMhq
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hPrev).1
              simpa [canonicalRelHistoryValue] using this
            exact hBwd γ M c' hMhq hγβ x (hMEq.symm ▸ hxγ)
        rw [hXEq]
    have hEqH : h = canonicalRelHistory A α := by
      apply mem_ext; intro p
      rw [mem_canonicalRelHistory]
      constructor
      · intro hph
        obtain ⟨β, M, c', rfl⟩ := hRowsPair p hph
        obtain ⟨β', pair', hEq1, X', c'', hEq2, hRow, _⟩ := hRows _ hph
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq1
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq2
        have hβsα : β ∈ succ α :=
          ((evalAmbientWithPred_boundedRelHistoryRow_iff A (succ α) h β M c' hRowsPair).mp hRow).1
        exact ⟨β, hβsα, congrArg (kpair β)
          (hValAgree ⟨β, hα.succ.of_mem hβsα⟩ hβsα M c' hph)⟩
      · rintro ⟨β, hβsα, rfl⟩
        obtain ⟨q, hqh, β', pair', hqEq, hβEq⟩ := hTot β hβsα
        obtain ⟨β'', M, c', hEqQ⟩ := hRowsPair _ hqh
        have hβ'' : β'' = β := ((kpair_iff.mp (hqEq.symm.trans hEqQ)).1).symm.trans hβEq
        have hMhq : (⟨β, ⟨M, c'⟩ₖ⟩ₖ : V) ∈ h := by rwa [← hβ'', ← hEqQ]
        have hPairEq := hValAgree ⟨β, hα.succ.of_mem hβsα⟩ hβsα M c' hMhq
        exact hPairEq ▸ hMhq
    have hYEq : Y = relativeConstructibleHierarchy A α := by
      have hVal := hValAgree ⟨α, hα⟩ (mem_succ_self α) Y certY hpYh
      have := (kpair_iff.mp hVal).1
      simpa [canonicalRelHistoryValue] using this
    exact ⟨hα, rfl, hYEq, hEqH⟩
  · rintro ⟨hα, rfl, rfl, rfl⟩
    have hRowsPair : ∀ q ∈ canonicalRelHistory A α, ∃ γ M c', q = ⟨γ, ⟨M, c'⟩ₖ⟩ₖ := by
      intro q hq
      obtain ⟨γ, _, rfl⟩ := mem_canonicalRelHistory.mp hq
      exact ⟨γ, relativeConstructibleHierarchy A γ, _, rfl⟩
    refine ⟨hα, rfl, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨β, hβsα, rfl⟩ := mem_canonicalRelHistory.mp hp
      have hβ : IsOrdinal β := hα.succ.of_mem hβsα
      obtain ⟨_, X, cert, hEqV⟩ := hRowsPair _ hp
      obtain ⟨rfl, hValEq⟩ := kpair_iff.mp hEqV
      refine ⟨β, canonicalRelHistoryValue A β, rfl, X, cert, hValEq, ?_, ?_⟩
      · apply (evalAmbientWithPred_boundedRelHistoryRow_iff A (succ α)
          (canonicalRelHistory A α) β X cert hRowsPair).mpr
        refine ⟨hβsα, ?_, ?_, ?_⟩
        · rintro rfl
          have h0 : ⟨X, cert⟩ₖ = ⟨(∅ : V), ∅⟩ₖ := by
            rw [← hValEq]
            change canonicalRelHistoryValue A (0 : V) = ⟨∅, ∅⟩ₖ
            exact canonicalRelHistoryValue_zero A
          exact kpair_iff.mp h0
        · intro γ hγβ hβSucc
          have hγ : IsOrdinal γ := hβ.of_mem hγβ
          have hγsα : γ ∈ succ α := hα.succ.transitive β hβsα γ hγβ
          have hStepVal : ⟨X, cert⟩ₖ =
              ⟨relativeConstructibleHierarchy A (succ γ),
                canonicalRelDefStepCert A (relativeConstructibleHierarchy A γ)⟩ₖ := by
            rw [← hValEq, hβSucc, canonicalRelHistoryValue_succ A hγ]
          obtain ⟨hXEq, hCEq⟩ := kpair_iff.mp hStepVal
          obtain ⟨_, M, c', hPrevEq⟩ := hRowsPair _
            (kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩)
          obtain ⟨rfl, hPrevVal⟩ := kpair_iff.mp hPrevEq
          have hMEq : M = relativeConstructibleHierarchy A γ := by
            have := (kpair_iff.mp hPrevVal).1
            simpa [canonicalRelHistoryValue] using this.symm
          refine ⟨M, c', hPrevEq ▸ kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩, ?_, ?_⟩
          · rw [hXEq, hMEq, relativeConstructibleHierarchy_succ A hγ]
          · rw [hCEq, hMEq]
        · rintro ⟨hNe, hNotSucc⟩
          have hLimβ : IsLimitOrdinal β := by
            refine ⟨hβ, by simpa [zero_def] using ne_empty_iff_isNonempty.mpr hNe, ?_⟩
            rintro ⟨γ, rfl⟩
            exact hNotSucc ⟨γ, mem_succ_self γ, rfl⟩
          have hLimVal : ⟨X, cert⟩ₖ = ⟨relativeConstructibleHierarchy A β, ∅⟩ₖ := by
            rw [← hValEq, canonicalRelHistoryValue_limit A hLimβ]
          obtain ⟨hXEq, hCEq⟩ := kpair_iff.mp hLimVal
          refine ⟨hCEq, ?_, ?_⟩
          · intro x hxX
            rw [hXEq, mem_relativeConstructibleHierarchy_limit A hLimβ] at hxX
            obtain ⟨γ, hγβ, hxγ⟩ := hxX
            have hγsα : γ ∈ succ α := hα.succ.transitive β hβsα γ hγβ
            obtain ⟨_, M, c', hPrevEq⟩ := hRowsPair _
              (kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩)
            obtain ⟨rfl, hPrevVal⟩ := kpair_iff.mp hPrevEq
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hPrevVal).1
              simpa [canonicalRelHistoryValue] using this.symm
            exact ⟨γ, hγβ, M, c', hPrevEq ▸ kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩,
              hMEq.symm ▸ hxγ⟩
          · intro γ M c' hMem hγβ x hxM
            have hValγ := (kpair_mem_canonicalRelHistory.mp hMem).2
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hValγ).1
              simpa [canonicalRelHistoryValue] using this
            rw [hXEq, mem_relativeConstructibleHierarchy_limit A hLimβ]
            exact ⟨γ, hγβ, hMEq ▸ hxM⟩
      · intro q hq
        obtain ⟨β', _, rfl⟩ := mem_canonicalRelHistory.mp hq
        exact ⟨β', canonicalRelHistoryValue A β', rfl, fun hEq ↦ hEq ▸ rfl⟩
    · intro β hβsα
      exact ⟨⟨β, canonicalRelHistoryValue A β⟩ₖ,
        kpair_mem_canonicalRelHistory.mpr ⟨hβsα, rfl⟩,
        β, canonicalRelHistoryValue A β, rfl, rfl⟩
    · have hMemA : ⟨α, canonicalRelHistoryValue A α⟩ₖ ∈ canonicalRelHistory A α :=
        kpair_mem_canonicalRelHistory.mpr ⟨mem_succ_self α, rfl⟩
      obtain ⟨_, X, cert, hEq⟩ := hRowsPair _ hMemA
      obtain ⟨_, hValEq⟩ := kpair_iff.mp hEq
      have hXEq : X = relativeConstructibleHierarchy A α := by
        have := (kpair_iff.mp hValEq).1
        simpa [canonicalRelHistoryValue] using this.symm
      exact ⟨⟨α, canonicalRelHistoryValue A α⟩ₖ, hMemA,
        α, canonicalRelHistoryValue A α, rfl, X, cert, hValEq, rfl, hXEq⟩

/-! ### Uniform Stage-Advance Bounds in `L_μ[A]` -/

theorem relativeConstructibleHierarchy_advance_mono (A : V) {α : V} (hα : IsOrdinal α)
    {k l : ℕ} (hkl : k ≤ l) :
    relativeConstructibleHierarchy A (constructibleStageAdvance α k) ⊆
      relativeConstructibleHierarchy A (constructibleStageAdvance α l) := by
  induction l, hkl using Nat.le_induction with
  | base => exact subset_refl _
  | succ l _ ih =>
    exact subset_trans ih
      (relativeConstructibleHierarchy_subset_succ A (constructibleStageAdvance_isOrdinal hα l))

theorem doubleton_mem_relativeConstructibleHierarchy_succ (A : V) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α)
    (hy : y ∈ relativeConstructibleHierarchy A α) :
    doubleton x y ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (relativeConstructibleHierarchy_isTransitive A hα)
  apply (godelDoubletonPresentation (V := V) Empty).mem_definablePowerSet_of_subset
    (relativeConstructibleHierarchy_isTransitive A hα) ![x, y]
    (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))
  intro z hz
  exact (mem_doubleton_iff.mp hz).elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)

theorem kpair_mem_relativeConstructibleHierarchy_advance_two (A : V) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α)
    (hy : y ∈ relativeConstructibleHierarchy A α) :
    (⟨x, y⟩ₖ : V) ∈ relativeConstructibleHierarchy A (constructibleStageAdvance α 2) := by
  have hS := doubleton_mem_relativeConstructibleHierarchy_succ A hα hx hx
  have hD := doubleton_mem_relativeConstructibleHierarchy_succ A hα hx hy
  simpa only [constructibleStageAdvance, SetTheory.kpair, pair_eq_doubleton] using
    doubleton_mem_relativeConstructibleHierarchy_succ A hα.succ hS hD

theorem insert_mem_relativeConstructibleHierarchy_succ (A : V) {α x s : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α)
    (hs : s ∈ relativeConstructibleHierarchy A α) :
    insert x s ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (relativeConstructibleHierarchy_isTransitive A hα)
  have hTrans := relativeConstructibleHierarchy_isTransitive A hα
  have hSub : insert x s ⊆ relativeConstructibleHierarchy A α := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzs
    · exact hx
    · exact hTrans.transitive s hs z hzs
  let φ : Semisentence ℒₛₑₜ 3 :=
    .rel Language.Set.Rel.eq ![#0, #1] ⋎ .rel Language.Set.Rel.mem ![#0, #2]
  apply mem_definablePowerSet_of_evalInSet φ ![x, s]
    (Fin.cases hx (Fin.cases hs (fun i ↦ Fin.elim0 i))) hSub
  intro z _
  rw [mem_insert]
  simp only [φ, evalInSet_or_iff, evalInSet_rel_iff, Semiformula.eval_rel]
  rfl

theorem IsFinite.mem_relativeConstructibleHierarchy_succ_of_subset (A : V) {α s : V}
    (hα : IsOrdinal α) (hs : IsFinite s) (hSub : s ⊆ relativeConstructibleHierarchy A α) :
    s ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (relativeConstructibleHierarchy_isTransitive A hα)
  by_cases hα0 : α = 0
  · have hs0 : s = ∅ := by
      apply mem_ext; intro x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (not_mem_empty hx).elim⟩
      have := hSub x hx
      rw [hα0, relativeConstructibleHierarchy_zero] at this
      exact this
    rw [hs0]
    exact mem_definablePowerSet_of_evalInSet ⊥ ![] (fun i ↦ Fin.elim0 i) (empty_subset _)
      (fun x hx ↦ by rw [hα0, relativeConstructibleHierarchy_zero] at hx; exact (not_mem_empty hx).elim)
  · have hClosed := internallyGodelGenerated_closed (relativeConstructibleHierarchy A α)
    have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated (relativeConstructibleHierarchy A α)) :=
      Language.DefinableRel.comp (P := IsInternalGodelGenerated)
        (Language.DefinableFunction.const (relativeConstructibleHierarchy A α))
        (Language.DefinableFunction.projection 0)
    have h0α : (0 : V) ∈ α := by
      letI := hα
      rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with hLt | hEq | hGt
      · exact hLt
      · exact (hα0 hEq.symm).elim
      · rw [zero_def] at hGt; exact (not_mem_empty hGt).elim
    have hEmpty : IsInternalGodelGenerated (relativeConstructibleHierarchy A α) (∅ : V) :=
      internallyGodelGenerated_of_mem
        (by simpa [zero_def] using ordinal_subset_relativeConstructibleHierarchy A hα _ h0α)
    have hGen : IsInternalGodelGenerated (relativeConstructibleHierarchy A α) s :=
      hClosed.finite_set hDef hEmpty hs (fun x hx ↦ internallyGodelGenerated_of_mem (hSub x hx))
    exact hGen.mem_definablePowerSet (relativeConstructibleHierarchy_isTransitive A hα) hSub

/-- `allClosedInternalFormulas V ∈ L_{ω+1}[A]`. -/
theorem allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ (A : V) :
    allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A (succ (ω : V)) := by
  rw [relativeConstructibleHierarchy_succ A IsOrdinal.ω,
    relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (isLimitOrdinal_omega (V := V)).transitive_cumulativeHierarchy
  have hSub : allClosedInternalFormulas V ⊆ cumulativeHierarchy (ω : V) := by
    intro z hz
    obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hz
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega)
      (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
  let φ : Semisentence ℒₛₑₜ 1 :=
    ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
      (boundedNumeralGraph 0 #2 ⋏
        (boundedKPairGraph #5 #4 #3 ⋏
          boundedInternalSetFormulaWitness.subst ![#2, #4, #3, #1, #0]))
  apply mem_definablePowerSet_of_evalInSet φ ![] (fun i ↦ Fin.elim0 i) hSub
  intro z hz
  have hTrans := (isLimitOrdinal_omega (V := V)).transitive_cumulativeHierarchy
  have hEval : evalInSet (cumulativeHierarchy (ω : V)) ![z] Empty.elim φ ↔
      ∃ n ∈ cumulativeHierarchy (ω : V), ∃ p ∈ cumulativeHierarchy (ω : V),
      ∃ e ∈ cumulativeHierarchy (ω : V), ∃ C ∈ cumulativeHierarchy (ω : V),
      ∃ U' ∈ cumulativeHierarchy (ω : V),
        e = (0 : V) ∧ z = ⟨n, p⟩ₖ ∧
        V ⊧/![e, n, p, C, U'] boundedInternalSetFormulaWitness := by
    simp only [φ, evalInSet_exs_iff, evalInSet_and_iff]
    refine exists_congr fun n ↦ and_congr_right fun hn ↦
      exists_congr fun p ↦ and_congr_right fun hp ↦
      exists_congr fun e ↦ and_congr_right fun he ↦
      exists_congr fun C ↦ and_congr_right fun hC ↦
      exists_congr fun U' ↦ and_congr_right fun hU' ↦ ?_
    have hEnv : ∀ i : Fin 6, ![U', C, e, p, n, z] i ∈ cumulativeHierarchy (ω : V) :=
      Fin.cases hU' (Fin.cases hC (Fin.cases he (Fin.cases hp (Fin.cases hn
        (Fin.cases hz (fun i ↦ Fin.elim0 i))))))
    have h1 := (boundedNumeralGraph_membershipBounded 0 #2).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![U', C, e, p, n, z] Empty.elim
      hEnv (fun i ↦ Empty.elim i)
    have h2 := (boundedKPairGraph_membershipBounded #5 #4 #3).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![U', C, e, p, n, z] Empty.elim
      hEnv (fun i ↦ Empty.elim i)
    have h3 := (boundedInternalSetFormulaWitness_membershipBounded.subst
      (![#2, #4, #3, #1, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 6)).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![U', C, e, p, n, z] Empty.elim
      hEnv (fun i ↦ Empty.elim i)
    rw [h1, h2, h3, eval_boundedNumeralGraph_iff, eval_boundedKPairGraph_iff,
      Semiformula.eval_substs]
    have hSubW : (fun i : Fin 5 ↦ Semiterm.val (standardStructure V)
        ![U', C, e, p, n, z] Empty.elim (![#2, #4, #3, #1, #0] i)) = ![e, n, p, C, U'] := by
      funext i; fin_cases i <;> rfl
    simp only [hSubW, Semiterm.val_bvar]
    rfl
  rw [hEval, mem_allClosedInternalFormulas]
  constructor
  · rintro ⟨n, p, rfl, hp⟩
    obtain ⟨C, hCHF, U', hU'HF, hWit⟩ :=
      hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
    exact ⟨n, mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega,
      p, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
      (0 : V), by simpa [zero_def] using (isLimitOrdinal_omega (V := V)).empty_mem_cumulativeHierarchy,
      C, hCHF, U', hU'HF, rfl, rfl, by simpa [zero_def] using hWit⟩
  · rintro ⟨n, _, p, _, e, _, C, _, U', _, rfl, rfl, hWit⟩
    exact ⟨n, p, rfl, boundedInternalSetFormulaWitness_sound (by simpa [zero_def] using hWit)⟩

/-- Given `ω ⊆ μ`, `N ⊆ L_μ[A]`, and `N ∈ L_{μ+1}[A]`, the full closed truth family
`nativeAssignmentTruthFamily N (allClosedInternalFormulas V)` lies in `L_{μ+9}[A]`
and its range lies in `L_{μ+10}[A]`. -/
theorem nativeAssignmentTruthFamily_allClosed_mem_relativeConstructibleHierarchy
    (A : V) {μ N : V} (hμ : IsOrdinal μ) (hωμ : (ω : V) ⊆ μ)
    (hNSub : N ⊆ relativeConstructibleHierarchy A μ)
    (hNMem : N ∈ relativeConstructibleHierarchy A (succ μ)) :
    internalFiniteAssignments N ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 4) ∧
    nativeAssignmentTruthFamily N (allClosedInternalFormulas V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 9) ∧
    range (nativeAssignmentTruthFamily N (allClosedInternalFormulas V)) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 10) := by
  have hωSub : (ω : V) ⊆ relativeConstructibleHierarchy A μ := fun n hn ↦
    ordinal_subset_relativeConstructibleHierarchy A hμ n (hωμ n hn)
  have hVωSub : cumulativeHierarchy (ω : V) ⊆ relativeConstructibleHierarchy A μ := by
    rw [← relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy A]
    exact relativeConstructibleHierarchy_mono A IsOrdinal.ω hμ hωμ
  have hFMem1 : allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A (succ μ) :=
    relativeConstructibleHierarchy_mono A IsOrdinal.ω.succ hμ.succ
      (fun x hx ↦ by
        rcases mem_succ_iff.mp hx with rfl | hxω
        · by_cases hEq : (ω : V) = μ
          · exact hEq ▸ mem_succ_self (ω : V)
          · have hLt : (ω : V) ∈ μ := by
              letI := hμ
              rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := μ) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl μ (hωμ μ h3)).elim
            exact mem_succ_iff.mpr (Or.inr hLt)
        · exact mem_succ_iff.mpr (Or.inr (hωμ x hxω)))
      _ (allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ A)
  have hTSub3 : internalFiniteAssignments N ⊆
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 3) := by
    intro t ht
    have hv := mem_internalFiniteAssignments_iff.mp ht
    letI := IsFunction.of_mem hv.2
    have hFinT : IsFinite t :=
      IsFunction.finite_of_finite_domain (by
        rw [domain_eq_of_mem_function hv.2]; exact IsFinite.of_mem_ω hv.1)
    apply hFinT.mem_relativeConstructibleHierarchy_succ_of_subset A
      (constructibleStageAdvance_isOrdinal hμ 2)
    intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hv.2).1 p hp)
    exact kpair_mem_relativeConstructibleHierarchy_advance_two A hμ
      (hωSub i (IsOrdinal.ω.transitive _ hv.1 i hi)) (hNSub x hx)
  have hTMem4 : internalFiniteAssignments N ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 4) := by
    change internalFiniteAssignments N ∈
      relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 3))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 3)]
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 3))
    exact internalFiniteAssignments_mem_definablePowerSet_of_subset
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 3))
      (subset_trans hωSub (relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 3 by decide)))
      (relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 3 by decide) _ hNMem)
      hTSub3
  have hSlice5 : ∀ n p : V, IsInternalSetFormula (∅ : V) n p →
      nativeAssignmentTruthSlice N n p ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) := by
    intro n p hp
    change nativeAssignmentTruthSlice N n p ∈
      relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 4))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 4)]
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 4))
    exact nativeAssignmentTruthSlice_mem_definablePowerSet
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 4))
      (relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 4 by decide) _ hNMem)
      hTMem4 hp
  have hFiniteFam8 : ∀ C U' : V, C ∈ cumulativeHierarchy (ω : V) →
      IsSupportedInternalSetFormulaCertificate (∅ : V) C U' →
      range (nativeAssignmentTruthFamily N C) ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance μ 6) ∧
        nativeAssignmentTruthFamily N C ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance μ 8) := by
    intro C U' hCHF hCert
    have hCFin : IsFinite C := isFinite_of_mem_cumulativeHierarchy_omega hCHF
    have hRangeFin : IsFinite (range (nativeAssignmentTruthFamily N C)) :=
      (nativeAssignmentTruthFamily.isFunction N C).range_isFinite (by simpa using hCFin)
    have hRangeSub5 : range (nativeAssignmentTruthFamily N C) ⊆
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) := by
      intro S hS
      obtain ⟨c, hc⟩ := mem_range_iff.mp hS
      obtain ⟨hcC, rfl⟩ := kpair_mem_nativeAssignmentTruthFamily.mp hc
      obtain ⟨n, _, p, _, rfl, _⟩ := hCert c hcC
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSlice5 n p (hCert.forget.formula hcC)
    have hRange6 : range (nativeAssignmentTruthFamily N C) ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 6) :=
      hRangeFin.mem_relativeConstructibleHierarchy_succ_of_subset A
        (constructibleStageAdvance_isOrdinal hμ 5) hRangeSub5
    have hFamSub7 : nativeAssignmentTruthFamily N C ⊆
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 7) := by
      intro z hz
      obtain ⟨c, hcC, rfl⟩ := mem_classFunctionRestriction.mp hz
      have hc5 : c ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 5 by decide) c
          (hVωSub c (isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive C hCHF c hcC))
      obtain ⟨n, _, p, _, rfl, _⟩ := hCert c hcC
      exact kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 5) hc5
        (by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSlice5 n p (hCert.forget.formula hcC))
    have hFam8 : nativeAssignmentTruthFamily N C ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 8) :=
      (nativeAssignmentTruthFamily_finite hCFin).mem_relativeConstructibleHierarchy_succ_of_subset A
        (constructibleStageAdvance_isOrdinal hμ 7) hFamSub7
    exact ⟨hRange6, hFam8⟩
  let M8 := relativeConstructibleHierarchy A (constructibleStageAdvance μ 8)
  have hM8Trans : IsTransitive M8 :=
    relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 8)
  have hLocalVer : ∀ n p v : V, IsInternalSetFormula (∅ : V) n p →
      v ∈ internalFiniteAssignments N →
      (evalInSet M8 ![N, n, p, v] Empty.elim nativeAssignmentTruthVerificationFormula ↔
        v ∈ nativeAssignmentTruthSlice N n p) := by
    intro n p v hp hvT
    have hNM8 : N ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 8 by decide) _ hNMem
    have hnM8 : n ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
        (hωSub n hp.context_mem_omega)
    have hpM8 : p ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
        (hVωSub p (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)))
    have hvM8 : v ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 3 ≤ 8 by decide) _ (hTSub3 v hvT)
    constructor
    · intro hVer
      have hSound := evalInSet_nativeAssignmentTruthVerificationFormula_sound hM8Trans
        ![N, n, p, v] (Fin.cases hNM8 (Fin.cases hnM8 (Fin.cases hpM8
          (Fin.cases hvM8 (fun i ↦ Fin.elim0 i))))) hVer
      exact mem_nativeAssignmentTruthSlice.mpr hSound
    · intro hvS
      obtain ⟨C, hCHF, U', hU'HF, hWit⟩ :=
        hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
      obtain ⟨hCert, hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWit
      obtain ⟨hW6, hH8⟩ := hFiniteFam8 C U' hCHF hCert
      have hZM8 : (∅ : V) ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
          (hVωSub ∅ (isLimitOrdinal_omega (V := V)).empty_mem_cumulativeHierarchy)
      have hCM8 : C ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _ (hVωSub C hCHF)
      have hU'M8 : U' ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _ (hVωSub U' hU'HF)
      have hTM8 : internalFiniteAssignments N ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 4 ≤ 8 by decide) _ hTMem4
      have hWM8 : range (nativeAssignmentTruthFamily N C) ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 6 ≤ 8 by decide) _ hW6
      simp only [nativeAssignmentTruthVerificationFormula, evalInSet_exs_iff]
      refine ⟨∅, hZM8, C, hCM8, U', hU'M8, internalFiniteAssignments N, hTM8,
        range (nativeAssignmentTruthFamily N C), hWM8, nativeAssignmentTruthFamily N C, hH8, ?_⟩
      have hEnv : ∀ i : Fin 10,
          (nativeAssignmentTruthFamily N C :> range (nativeAssignmentTruthFamily N C) :>
            internalFiniteAssignments N :> U' :> C :> (∅ : V) :> ![N, n, p, v]) i ∈ M8 :=
        Fin.cases hH8 (Fin.cases hWM8 (Fin.cases hTM8 (Fin.cases hU'M8 (Fin.cases hCM8
          (Fin.cases hZM8 (Fin.cases hNM8 (Fin.cases hnM8 (Fin.cases hpM8
            (Fin.cases hvM8 (fun i ↦ Fin.elim0 i))))))))))
      rw [boundedNativeAssignmentTruthRoot_membershipBounded.evalInSet_iff
        (fun a ha b hb ↦ hM8Trans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ Empty.elim i)]
      have hLk : NativeAssignmentTruthLookup (nativeAssignmentTruthFamily N C) C n p
          (nativeAssignmentTruthSlice N n p) :=
        ⟨hRoot, kpair_mem_nativeAssignmentTruthFamily.mpr ⟨hRoot, by simp⟩⟩
      exact (eval_boundedNativeAssignmentTruthRoot_iff _).mpr
        ⟨nativeAssignmentTruthFamily_satisfies_certificate hCert,
          nativeAssignmentTruthSlice N n p, mem_range_of_kpair_mem hLk.2, hLk, hvS⟩
  let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
  have hHSub8 : H ⊆ M8 := by
    intro z hz
    obtain ⟨c, hcF, rfl⟩ := mem_classFunctionRestriction.mp hz
    obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hcF
    have hc5 : (⟨n, p⟩ₖ : V) ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 5 by decide) _
        (hVωSub _ (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega)
          (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))))
    have hPair7 : (⟨⟨n, p⟩ₖ, nativeAssignmentTruthSlice N (kpair.π₁ ⟨n, p⟩ₖ) (kpair.π₂ ⟨n, p⟩ₖ)⟩ₖ : V) ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 7) := by
      simpa only [constructibleStageAdvance, kpair.π₁_kpair, kpair.π₂_kpair] using
        kpair_mem_relativeConstructibleHierarchy_advance_two A
          (constructibleStageAdvance_isOrdinal hμ 5) hc5 (hSlice5 n p hp)
    exact relativeConstructibleHierarchy_advance_mono A hμ (show 7 ≤ 8 by decide) _ hPair7
  have hHMem9 : H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 9) := by
    change H ∈ relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 8))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 8)]
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A) hM8Trans
    -- Parameters in M8: (F, N, T) = (#1, #2, #3); target variable z = #0.
    let φH : Semisentence ℒₛₑₜ 4 :=
      ∃⁰ ∃⁰ ∃⁰ ∃⁰
        (boundedKPairGraph #1 #3 #2 ⋏
          (.rel Language.Set.Rel.mem ![#1, #5] ⋏
            (boundedKPairGraph #4 #1 #0 ⋏
              (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #8]) ⋏
                membershipBall #7
                  ((.rel Language.Set.Rel.mem ![#0, #1]) ⭤
                    nativeAssignmentTruthVerificationFormula.subst ![#7, #4, #3, #0])))))
    have hFM8 : allClosedInternalFormulas V ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 8 by decide) _ hFMem1
    have hNM8 : N ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 8 by decide) _ hNMem
    have hTM8 : internalFiniteAssignments N ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 4 ≤ 8 by decide) _ hTMem4
    apply mem_definablePowerSet_of_evalInSet φH
      ![allClosedInternalFormulas V, N, internalFiniteAssignments N]
      (Fin.cases hFM8 (Fin.cases hNM8 (Fin.cases hTM8 (fun i ↦ Fin.elim0 i)))) hHSub8
    intro z hzM8
    have hBallEval : ∀ {k : ℕ} (e : Fin k → V) (he : ∀ i, e i ∈ M8) (t : Semiterm ℒₛₑₜ Empty k)
        (ψ : Semisentence ℒₛₑₜ (k + 1)),
        evalInSet M8 e Empty.elim (membershipBall t ψ) ↔
          ∀ v ∈ t.valm V e Empty.elim, evalInSet M8 (v :> e) Empty.elim ψ := by
      intro k e he t ψ
      have htM : t.valm V e Empty.elim ∈ M8 := by
        cases t with
        | bvar i => exact he i
        | fvar a => exact Empty.elim a
        | func f _ => exact Empty.elim f
      have hVal : ∀ v : V,
          (fun i : Fin 2 ↦ Semiterm.valm V (v :> e) Empty.elim (![#0, Rew.bShift t] i)) =
            ![v, t.valm V e Empty.elim] := by
        intro v; funext i; fin_cases i <;> simp [Semiterm.val_bShift]
      simp only [membershipBall, evalInSet_all_iff, evalInSet_or_iff, evalInSet_nrel_iff]
      constructor
      · intro hAll v hv
        have hDisj := hAll v (hM8Trans.transitive _ htM v hv)
        have hNotMem : ¬ Semiformula.Evalm V (v :> e) Empty.elim
            (.nrel Language.Set.Rel.mem ![#0, Rew.bShift t]) := by
          rw [Semiformula.eval_nrel, hVal]
          exact not_not.mpr hv
        exact hDisj.resolve_left hNotMem
      · intro hAll v _
        by_cases hv : v ∈ t.valm V e Empty.elim
        · exact Or.inr (hAll v hv)
        · left; rw [Semiformula.eval_nrel, hVal]; exact hv
    have hEval : evalInSet M8 ![z, allClosedInternalFormulas V, N, internalFiniteAssignments N]
        Empty.elim φH ↔
        ∃ n ∈ M8, ∃ p ∈ M8, ∃ c ∈ M8, ∃ S ∈ M8,
          c = ⟨n, p⟩ₖ ∧ c ∈ allClosedInternalFormulas V ∧ z = ⟨c, S⟩ₖ ∧
          S ⊆ internalFiniteAssignments N ∧
          ∀ v ∈ internalFiniteAssignments N,
            v ∈ S ↔ evalInSet M8 ![N, n, p, v] Empty.elim nativeAssignmentTruthVerificationFormula := by
      simp only [φH, evalInSet_exs_iff, evalInSet_and_iff]
      refine exists_congr fun n ↦ and_congr_right fun hn ↦
        exists_congr fun p ↦ and_congr_right fun hp ↦
        exists_congr fun c ↦ and_congr_right fun hc ↦
        exists_congr fun S ↦ and_congr_right fun hS ↦ ?_
      have hEnv : ∀ i : Fin 8,
          ![S, c, p, n, z, allClosedInternalFormulas V, N, internalFiniteAssignments N] i ∈ M8 :=
        Fin.cases hS (Fin.cases hc (Fin.cases hp (Fin.cases hn (Fin.cases hzM8
          (Fin.cases hFM8 (Fin.cases hNM8 (Fin.cases hTM8 (fun i ↦ Fin.elim0 i))))))))
      have h1 := (boundedKPairGraph_membershipBounded #1 #3 #2).evalInSet_iff
        (fun a ha b hb ↦ hM8Trans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ Empty.elim i)
      have h2 := (boundedKPairGraph_membershipBounded #4 #1 #0).evalInSet_iff
        (fun a ha b hb ↦ hM8Trans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ Empty.elim i)
      rw [h1, h2, eval_boundedKPairGraph_iff, eval_boundedKPairGraph_iff,
        evalInSet_rel_iff, hBallEval _ hEnv, hBallEval _ hEnv]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
      · simp only [evalInSet_rel_iff, subset_def]
        rfl
      · refine forall₂_congr fun v hvT ↦ ?_
        have hEnv9 : ∀ i : Fin 9,
            (v :> ![S, c, p, n, z, allClosedInternalFormulas V, N, internalFiniteAssignments N]) i ∈ M8 :=
          Fin.cases (hM8Trans.transitive _ hTM8 v hvT) hEnv
        rw [evalInSet_iff_iff _ hEnv9, evalInSet_rel_iff,
          evalInSet_closed_subst M8 nativeAssignmentTruthVerificationFormula
            (![#7, #4, #3, #0] : Fin 4 → Semiterm ℒₛₑₜ Empty 9) _ hEnv9]
        have hSubV : (fun i : Fin 4 ↦ Semiterm.valm V
            (v :> ![S, c, p, n, z, allClosedInternalFormulas V, N, internalFiniteAssignments N])
              Empty.elim ((![#7, #4, #3, #0] : Fin 4 → Semiterm ℒₛₑₜ Empty 9) i)) = ![N, n, p, v] := by
          funext i; fin_cases i <;> rfl
        rw [hSubV]
        rfl
    rw [hEval]
    constructor
    · intro hzH
      obtain ⟨c, hcF, rfl⟩ := mem_classFunctionRestriction.mp hzH
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hcF
      have hnM8 : n ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
          (hωSub n hp.context_mem_omega)
      have hpM8 : p ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
          (hVωSub p (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)))
      have hcM8 : (⟨n, p⟩ₖ : V) ∈ M8 := hM8Trans.transitive _ hFM8 _ hcF
      have hSM8 : nativeAssignmentTruthSlice N n p ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 5 ≤ 8 by decide) _ (hSlice5 n p hp)
      refine ⟨n, hnM8, p, hpM8, ⟨n, p⟩ₖ, hcM8, nativeAssignmentTruthSlice N n p, hSM8,
        rfl, hcF, by simp, nativeAssignmentTruthSlice_subset N n p, ?_⟩
      intro v hvT
      exact (hLocalVer n p v hp hvT).symm
    · rintro ⟨n, _, p, _, c, _, S, _, rfl, hcF, rfl, hST, hEquiv⟩
      have hp := kpair_mem_allClosedInternalFormulas.mp hcF
      have hSEq : S = nativeAssignmentTruthSlice N n p := by
        apply mem_ext; intro v
        constructor
        · intro hvS
          exact (hLocalVer n p v hp (hST v hvS)).mp ((hEquiv v (hST v hvS)).mp hvS)
        · intro hvSl
          have hvT := nativeAssignmentTruthSlice_subset N n p v hvSl
          exact (hEquiv v hvT).mpr ((hLocalVer n p v hp hvT).mpr hvSl)
      rw [hSEq]
      exact kpair_mem_nativeAssignmentTruthFamily.mpr ⟨hcF, by simp⟩
  have hWMem10 : range H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 10) := by
    change range H ∈ relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 9))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 9)]
    have hTrans9 :=
      relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 9)
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A) hTrans9
    have hWSub9 : range H ⊆ relativeConstructibleHierarchy A (constructibleStageAdvance μ 9) := by
      intro S hS
      obtain ⟨c, hc⟩ := mem_range_iff.mp hS
      obtain ⟨hcF, rfl⟩ := kpair_mem_nativeAssignmentTruthFamily.mp hc
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hcF
      exact relativeConstructibleHierarchy_advance_mono A hμ (show 5 ≤ 9 by decide) _
        (by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSlice5 n p hp)
    let φW : Semisentence ℒₛₑₜ 2 := boundedRangeMemGraph #0 #1
    apply mem_definablePowerSet_of_evalInSet φW ![H]
      (Fin.cases hHMem9 (fun i ↦ Fin.elim0 i)) hWSub9
    intro S hS9
    rw [(boundedRangeMemGraph_membershipBounded #0 #1).evalInSet_iff
      (fun a ha b hb ↦ hTrans9.transitive a ha b hb) ![S, H] Empty.elim
      (Fin.cases hS9 (Fin.cases hHMem9 (fun i ↦ Fin.elim0 i))) (fun i ↦ Empty.elim i),
      eval_boundedRangeMemGraph_iff]
    rfl
  exact ⟨hTMem4, hHMem9, hWMem10⟩

/-- Uniform stage placement for the canonical step certificate `canonicalRelDefStepCert A (L_β[A])`:
whenever `β ⊆ μ` and `ω ⊆ μ`, it lies in `L_{μ + 19}[A]`. -/
theorem canonicalRelDefStepCert_mem_relativeConstructibleHierarchy (A : V) {β μ : V}
    (hβ : IsOrdinal β) (hμ : IsOrdinal μ) (hβμ : β ⊆ μ) (hωμ : (ω : V) ⊆ μ) :
    canonicalRelDefStepCert A (relativeConstructibleHierarchy A β) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
  let M := relativeConstructibleHierarchy A β
  let I := A ∩ M
  let N := insert I M
  let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
  have hMSub : M ⊆ relativeConstructibleHierarchy A μ :=
    relativeConstructibleHierarchy_mono A hβ hμ hβμ
  have hIMem1 : I ∈ relativeConstructibleHierarchy A (succ μ) := by
    have hIβ : I ∈ relativeConstructibleHierarchy A (succ β) := by
      rw [relativeConstructibleHierarchy_succ A hβ]
      exact inter_mem_relativeDefinablePowerSet (A := A) (relativeConstructibleHierarchy_isTransitive A hβ)
    exact relativeConstructibleHierarchy_mono A hβ.succ hμ.succ
      (fun x hx ↦ by
        rcases mem_succ_iff.mp hx with hEqx | hxβ
        · rw [hEqx]
          by_cases hEq : β = μ
          · exact hEq ▸ mem_succ_self β
          · have hLt : β ∈ μ := by
              letI := hβ; letI := hμ
              rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl μ (hβμ μ h3)).elim
            exact mem_succ_iff.mpr (Or.inr hLt)
        · exact mem_succ_iff.mpr (Or.inr (hβμ x hxβ)))
      _ hIβ
  have hMMem1 : M ∈ relativeConstructibleHierarchy A (succ μ) := by
    by_cases hEq : β = μ
    · subst hEq; exact relativeConstructibleHierarchy_mem_succ A hβ
    · have hLt : β ∈ μ := by
        letI := hβ; letI := hμ
        rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
        · exact h1
        · exact (hEq h2).elim
        · exact (mem_irrefl μ (hβμ μ h3)).elim
      exact relativeConstructibleHierarchy_subset_succ A hμ _
        (relativeConstructibleHierarchy_mem_of_mem A hμ hLt)
  have hNSub1 : N ⊆ relativeConstructibleHierarchy A (succ μ) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxM
    · exact hIMem1
    · exact relativeConstructibleHierarchy_subset_succ A hμ x (hMSub x hxM)
  have hNMem2 : N ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 2) :=
    insert_mem_relativeConstructibleHierarchy_succ A hμ.succ hIMem1 hMMem1
  have hωμ1 : (ω : V) ⊆ succ μ := fun n hn ↦ mem_succ_iff.mpr (Or.inr (hωμ n hn))
  obtain ⟨hT5, hH10, hW11⟩ :=
    nativeAssignmentTruthFamily_allClosed_mem_relativeConstructibleHierarchy A hμ.succ hωμ1
      hNSub1 hNMem2
  have hWH13 : (⟨range H, H⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 13) := by
    have hH11 : H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 11) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 10 ≤ 11 by decide) _
        (by simpa [constructibleStageAdvance] using hH10)
    have hW11' : range H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 11) := by
      simpa [constructibleStageAdvance] using hW11
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 11) hW11' hH11
  have hTWH15 : (⟨internalFiniteAssignments N, ⟨range H, H⟩ₖ⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 15) := by
    have hT13 : internalFiniteAssignments N ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 13) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 5 ≤ 13 by decide) _
        (by simpa [constructibleStageAdvance] using hT5)
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 13) hT13 hWH13
  have hNTWH17 : (⟨N, ⟨internalFiniteAssignments N, ⟨range H, H⟩ₖ⟩ₖ⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 17) := by
    have hN15 : N ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 15) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 2 ≤ 15 by decide) _ hNMem2
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 15) hN15 hTWH15
  have hI17 : I ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 17) :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 17 by decide) _ hIMem1
  simpa [canonicalRelDefStepCert, M, I, N, H, constructibleStageAdvance] using
    kpair_mem_relativeConstructibleHierarchy_advance_two A
      (constructibleStageAdvance_isOrdinal hμ 17) hI17 hNTWH17

/-- Uniform row bound: for `β ⊆ μ` and `ω ⊆ μ`, the row `⟨β, canonicalRelHistoryValue A β⟩ₖ`
lies in `L_{μ + 23}[A]`. -/
theorem canonicalRelHistoryRow_mem_relativeConstructibleHierarchy (A : V) {β μ : V}
    (hβ : IsOrdinal β) (hμ : IsOrdinal μ) (hβμ : β ⊆ μ) (hωμ : (ω : V) ⊆ μ) :
    (⟨β, canonicalRelHistoryValue A β⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 23) := by
  have hβ19 : β ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
    have hβ1 : β ∈ relativeConstructibleHierarchy A (succ μ) := by
      by_cases hEq : β = μ
      · subst hEq; exact ordinal_mem_relativeConstructibleHierarchy_succ A hβ
      · have hLt : β ∈ μ := by
          letI := hβ; letI := hμ
          rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
          · exact h1
          · exact (hEq h2).elim
          · exact (mem_irrefl μ (hβμ μ h3)).elim
        exact relativeConstructibleHierarchy_subset_succ A hμ _
          (ordinal_subset_relativeConstructibleHierarchy A hμ β hLt)
    exact relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 19 by decide) _ hβ1
  have hStage19 : relativeConstructibleHierarchy A β ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
    have hStage1 : relativeConstructibleHierarchy A β ∈
        relativeConstructibleHierarchy A (succ μ) := by
      by_cases hEq : β = μ
      · subst hEq; exact relativeConstructibleHierarchy_mem_succ A hβ
      · have hLt : β ∈ μ := by
          letI := hβ; letI := hμ
          rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
          · exact h1
          · exact (hEq h2).elim
          · exact (mem_irrefl μ (hβμ μ h3)).elim
        exact relativeConstructibleHierarchy_subset_succ A hμ _
          (relativeConstructibleHierarchy_mem_of_mem A hμ hLt)
    exact relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 19 by decide) _ hStage1
  have hCert19 : kpair.π₂ (canonicalRelHistoryValue A β) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
    by_cases h0 : β = 0
    · rw [h0, canonicalRelHistoryValue_zero, kpair.π₂_kpair]
      exact relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 19 by decide) _
        (by
          rw [← zero_def]
          exact ordinal_subset_relativeConstructibleHierarchy A hμ 0 (hωμ 0 zero_mem_ω))
    by_cases hS : ∃ γ, β = succ γ
    · obtain ⟨γ, rfl⟩ := hS
      have hγ : IsOrdinal γ := hβ.of_mem (mem_succ_self γ)
      rw [canonicalRelHistoryValue_succ A hγ, kpair.π₂_kpair]
      have hγμ : γ ⊆ μ := fun x hx ↦ hβμ x (mem_succ_iff.mpr (Or.inr hx))
      exact canonicalRelDefStepCert_mem_relativeConstructibleHierarchy A hγ hμ hγμ hωμ
    · have hLimβ : IsLimitOrdinal β := ⟨hβ, h0, hS⟩
      rw [canonicalRelHistoryValue_limit A hLimβ, kpair.π₂_kpair]
      exact relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 19 by decide) _
        (by
          rw [← zero_def]
          exact ordinal_subset_relativeConstructibleHierarchy A hμ 0 (hωμ 0 zero_mem_ω))
  have hVal21 : canonicalRelHistoryValue A β ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 21) := by
    have hEq : canonicalRelHistoryValue A β =
        ⟨relativeConstructibleHierarchy A β, kpair.π₂ (canonicalRelHistoryValue A β)⟩ₖ := by
      simp [canonicalRelHistoryValue]
    rw [hEq]
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 19) hStage19 hCert19
  have hβ21 : β ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 21) :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 19 ≤ 21 by decide) _ hβ19
  simpa [constructibleStageAdvance] using
    kpair_mem_relativeConstructibleHierarchy_advance_two A
      (constructibleStageAdvance_isOrdinal hμ 21) hβ21 hVal21

/-- For every `n ∈ ω`, the finite canonical history `canonicalRelHistory A n` lies in `L_{ω+24}[A]`. -/
theorem canonicalRelHistory_mem_omega_advance_24 (A : V) {n : V} (hn : n ∈ (ω : V)) :
    canonicalRelHistory A n ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance (ω : V) 24) := by
  letI : IsFunction (canonicalRelHistory A n) := classFunctionRestriction.isFunction _ _ _
  have hFin : IsFinite (canonicalRelHistory A n) :=
    IsFunction.finite_of_finite_domain (by
      rw [canonicalRelHistory, domain_classFunctionRestriction]
      exact IsFinite.of_mem_ω (ω_succ_closed hn))
  apply hFin.mem_relativeConstructibleHierarchy_succ_of_subset A
    (constructibleStageAdvance_isOrdinal IsOrdinal.ω 23)
  intro p hp
  obtain ⟨k, hksn, rfl⟩ := mem_canonicalRelHistory.mp hp
  have hkω : k ∈ (ω : V) := IsOrdinal.ω.transitive (succ n) (ω_succ_closed hn) k hksn
  exact canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A (IsOrdinal.nat hkω)
    IsOrdinal.ω (IsOrdinal.ω.transitive k hkω) (subset_refl _)

/-- Uniform stage placement for every canonical history `canonicalRelHistory A α` with `ω ⊆ α`:
`canonicalRelHistory A α ∈ L_{α + 25}[A]`. -/
theorem canonicalRelHistory_mem_advance_25 (A : V) {α : V} (hα : IsOrdinal α) (hωα : (ω : V) ⊆ α) :
    canonicalRelHistory A α ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance α 25) := by
  have hAll : ∀ α : Ordinal V, (ω : V) ⊆ α.val →
      canonicalRelHistory A α.val ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance α.val 25) := by
    apply transfinite_induction
      (P := fun α ↦ (ω : V) ⊆ α →
        canonicalRelHistory A α ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance α 25)) (by definability)
    intro αOrd ih hωα
    let α := αOrd.val
    have hα : IsOrdinal α := αOrd.ordinal
    change canonicalRelHistory A α ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance α 25)
    by_cases h0 : α = 0
    · have hMem : (0 : V) ∈ α := hωα (0 : V) zero_mem_ω
      rw [h0, zero_def] at hMem
      exact (not_mem_empty hMem).elim
    by_cases hS : ∃ γ, α = succ γ
    · obtain ⟨γ, hαSucc⟩ := hS
      have hγ : IsOrdinal γ := hα.of_mem (hαSucc ▸ mem_succ_self γ)
      have hωγ : (ω : V) ⊆ γ := by
        intro n hn
        have hsn : succ n ∈ succ γ := hαSucc ▸ hωα (succ n) (ω_succ_closed hn)
        rcases mem_succ_iff.mp hsn with hEq | hLt
        · exact hEq ▸ mem_succ_self n
        · exact hγ.transitive (succ n) hLt n (mem_succ_self n)
      have hγLt : γ ∈ αOrd.val := by
        change γ ∈ α
        rw [hαSucc]
        exact mem_succ_self γ
      have hPrev : canonicalRelHistory A γ ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance γ 25) :=
        ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγLt) hωγ
      have hRow : (⟨succ γ, canonicalRelHistoryValue A (succ γ)⟩ₖ : V) ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance γ 25) := by
        have hRow24 := canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A hγ.succ hγ.succ
          (subset_refl _) (fun n hn ↦ mem_succ_iff.mpr (Or.inr (hωγ n hn)))
        exact relativeConstructibleHierarchy_advance_mono A hγ (show 24 ≤ 25 by decide) _
          (by simpa [constructibleStageAdvance] using hRow24)
      have hEqIns : canonicalRelHistory A (succ γ) =
          insert ⟨succ γ, canonicalRelHistoryValue A (succ γ)⟩ₖ
            (canonicalRelHistory A γ) := by
        apply mem_ext; intro p
        simp only [mem_canonicalRelHistory, mem_insert, mem_succ_iff]
        constructor
        · rintro ⟨β, rfl | hβ, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨β, hβ, rfl⟩
        · rintro (rfl | ⟨β, hβ, rfl⟩)
          · exact ⟨succ γ, Or.inl rfl, rfl⟩
          · exact ⟨β, Or.inr hβ, rfl⟩
      rw [hαSucc, hEqIns]
      simpa [constructibleStageAdvance] using
        insert_mem_relativeConstructibleHierarchy_succ A
          (constructibleStageAdvance_isOrdinal hγ 25) hRow hPrev
    · -- Limit ordinal `α` with `ω ⊆ α` (`α = ω` or `ω ∈ α`).
      have hLimα : IsLimitOrdinal α := ⟨hα, h0, hS⟩
      let M24 := relativeConstructibleHierarchy A (constructibleStageAdvance α 24)
      have hM24Trans : IsTransitive M24 :=
        relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hα 24)
      have hPrevMem : ∀ β ∈ α, canonicalRelHistory A β ∈ M24 := by
        intro β hβα
        have hβ : IsOrdinal β := hα.of_mem hβα
        by_cases hβω : β ∈ (ω : V)
        · exact relativeConstructibleHierarchy_mono A
            (constructibleStageAdvance_isOrdinal IsOrdinal.ω 24)
            (constructibleStageAdvance_isOrdinal hα 24)
            (by
              have hStep : ∀ k : ℕ, constructibleStageAdvance (ω : V) k ⊆
                  constructibleStageAdvance α k := by
                intro k; induction k with
                | zero => exact hωα
                | succ k ihk =>
                  intro x hx
                  rcases mem_succ_iff.mp hx with hEqx | hLt
                  · rw [hEqx]
                    by_cases hEq : constructibleStageAdvance (ω : V) k = constructibleStageAdvance α k
                    · exact hEq ▸ mem_succ_self _
                    · have hLt' : constructibleStageAdvance (ω : V) k ∈
                          constructibleStageAdvance α k := by
                        letI := constructibleStageAdvance_isOrdinal (IsOrdinal.ω (V := V)) k
                        letI := constructibleStageAdvance_isOrdinal hα k
                        rcases IsOrdinal.mem_trichotomy
                          (α := constructibleStageAdvance (ω : V) k)
                          (β := constructibleStageAdvance α k) with h1 | h2 | h3
                        · exact h1
                        · exact (hEq h2).elim
                        · exact (mem_irrefl _ (ihk _ h3)).elim
                      exact mem_succ_iff.mpr (Or.inr hLt')
                  · exact mem_succ_iff.mpr (Or.inr (ihk x hLt))
              exact hStep 24)
            _ (canonicalRelHistory_mem_omega_advance_24 A hβω)
        · have hωβ : (ω : V) ⊆ β := by
            letI := hβ
            rcases IsOrdinal.mem_trichotomy (α := β) (β := (ω : V)) with h1 | rfl | h3
            · exact (hβω h1).elim
            · exact subset_refl _
            · exact hβ.transitive (ω : V) h3
          have hβ25 := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα) hωβ
          have hβ25α : constructibleStageAdvance β 25 ∈ α :=
            constructibleStageAdvance_mem_limit hLimα hβα 25
          exact relativeConstructibleHierarchy_advance_mono A hα (show 0 ≤ 24 by decide) _
            (relativeConstructibleHierarchy_subset_of_mem A hα hβ25α _ hβ25)
      have hSub24 : canonicalRelHistory A α ⊆ M24 := by
        intro p hp
        obtain ⟨β, hβsα, rfl⟩ := mem_canonicalRelHistory.mp hp
        have hβ : IsOrdinal β := hα.succ.of_mem hβsα
        have hβSub : β ⊆ α := by
          rcases mem_succ_iff.mp hβsα with hEq | hβα
          · rw [hEq]
          · exact hα.transitive β hβα
        exact relativeConstructibleHierarchy_advance_mono A hα (show 23 ≤ 24 by decide) _
          (canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A hβ hα hβSub hωα)
      let newRow : V := ⟨α, canonicalRelHistoryValue A α⟩ₖ
      have hNewRow24 : newRow ∈ M24 :=
        relativeConstructibleHierarchy_advance_mono A hα (show 23 ≤ 24 by decide) _
          (canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A hα hα (subset_refl _) hωα)
      have hωM24 : (ω : V) ∈ M24 := by
        have hω1 : (ω : V) ∈ relativeConstructibleHierarchy A (succ α) := by
          by_cases hEq : (ω : V) = α
          · rw [hEq]; exact ordinal_mem_relativeConstructibleHierarchy_succ A hα
          · have hLt : (ω : V) ∈ α := by
              letI := hα
              rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := α) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl α (hωα α h3)).elim
            exact relativeConstructibleHierarchy_subset_succ A hα _
              (ordinal_subset_relativeConstructibleHierarchy A hα (ω : V) hLt)
        exact relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _ hω1
      have hUM24 : cumulativeHierarchy (ω : V) ∈ M24 := by
        have hU1 : cumulativeHierarchy (ω : V) ∈ relativeConstructibleHierarchy A (succ α) := by
          rw [← relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy A]
          by_cases hEq : (ω : V) = α
          · rw [hEq]; exact relativeConstructibleHierarchy_mem_succ A hα
          · have hLt : (ω : V) ∈ α := by
              letI := hα
              rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := α) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl α (hωα α h3)).elim
            exact relativeConstructibleHierarchy_subset_succ A hα _
              (relativeConstructibleHierarchy_mem_of_mem A hα hLt)
        exact relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _ hU1
      have hFM24 : allClosedInternalFormulas V ∈ M24 := by
        have hF1 : allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A (succ α) :=
          relativeConstructibleHierarchy_mono A IsOrdinal.ω.succ hα.succ
            (fun x hx ↦ by
              rcases mem_succ_iff.mp hx with hEqx | hxω
              · rw [hEqx]
                by_cases hEq : (ω : V) = α
                · exact hEq ▸ mem_succ_self (ω : V)
                · have hLt : (ω : V) ∈ α := by
                    letI := hα
                    rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := α) with h1 | h2 | h3
                    · exact h1
                    · exact (hEq h2).elim
                    · exact (mem_irrefl α (hωα α h3)).elim
                  exact mem_succ_iff.mpr (Or.inr hLt)
              · exact mem_succ_iff.mpr (Or.inr (hωα x hxω)))
            _ (allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ A)
        exact relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _ hF1
      have hαM24 : α ∈ M24 :=
        relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _
          (ordinal_mem_relativeConstructibleHierarchy_succ A hα)
      change canonicalRelHistory A α ∈
        relativeConstructibleHierarchy A (succ (constructibleStageAdvance α 24))
      rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hα 24)]
      -- Define `canonicalRelHistory A α` over `(M24, ∈, A ∩ M24)` with parameters
      -- `(newRow, α, ω, V_ω, allClosedInternalFormulas V) = (#1, #2, #3, #4, #5)` and `#0 = p`.
      let φLim : Semisentence ℒₛₑₜP 6 :=
        .rel (Sum.inl Language.Set.Rel.eq) ![#0, #1] ⋎
          predMembershipBex #2
            (∃⁰ ∃⁰ ∃⁰
              (boundedRelHistoryCert.subst ![#7, #8, #9, #3, #2, #1, #0] ⋏
                .rel (Sum.inl Language.Set.Rel.mem) ![#4, #0]))
      apply mem_relativeDefinablePowerSet_of_evalInSetWithPred φLim
        ![newRow, α, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V]
        (Fin.cases hNewRow24 (Fin.cases hαM24 (Fin.cases hωM24 (Fin.cases hUM24
          (Fin.cases hFM24 (fun i ↦ Fin.elim0 i)))))) hSub24
      intro p hpM24
      have hEval : evalInSetWithPred M24 A
          ![p, newRow, α, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V]
          Empty.elim φLim ↔
          p = newRow ∨
            ∃ β ∈ α, ∃ sβ ∈ M24, ∃ Y ∈ M24, ∃ h' ∈ M24,
              IsOrdinal β ∧ sβ = succ β ∧ Y = relativeConstructibleHierarchy A β ∧
              h' = canonicalRelHistory A β ∧ p ∈ h' := by
        simp only [φLim, evalInSetWithPred_or, evalInSetWithPred_rel_eq,
          Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine or_congr Iff.rfl ?_
        have hBex : ∀ ψ : Semiformula ℒₛₑₜP Empty 7,
            evalInSetWithPred M24 A
              ![p, newRow, α, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V]
              Empty.elim (predMembershipBex #2 ψ) ↔
              ∃ β ∈ α, evalInSetWithPred M24 A
                ![β, p, newRow, α, (ω : V), cumulativeHierarchy (ω : V),
                  allClosedInternalFormulas V] Empty.elim ψ := by
          intro ψ
          simp only [predMembershipBex, evalInSetWithPred_exs, evalInSetWithPred_and,
            evalInSetWithPred_rel_mem, Semiterm.val_bShift, Semiterm.val_bvar,
            Matrix.cons_val_zero]
          constructor
          · rintro ⟨β, _, hβα, hψ⟩; exact ⟨β, hβα, hψ⟩
          · rintro ⟨β, hβα, hψ⟩; exact ⟨β, hM24Trans.transitive α hαM24 β hβα, hβα, hψ⟩
        rw [hBex]
        refine exists_congr fun β ↦ and_congr_right fun hβα ↦ ?_
        simp only [evalInSetWithPred_exs, evalInSetWithPred_and, evalInSetWithPred_rel_mem]
        refine exists_congr fun sβ ↦ and_congr_right fun hsβ ↦
          exists_congr fun Y ↦ and_congr_right fun hY ↦
          exists_congr fun h' ↦ and_congr_right fun hh' ↦ ?_
        have hβM24 : β ∈ M24 := hM24Trans.transitive α hαM24 β hβα
        have hEnv : ∀ i : Fin 10,
            ![h', Y, sβ, β, p, newRow, α, (ω : V), cumulativeHierarchy (ω : V),
              allClosedInternalFormulas V] i ∈ M24 :=
          Fin.cases hh' (Fin.cases hY (Fin.cases hsβ (Fin.cases hβM24 (Fin.cases hpM24
            (Fin.cases hNewRow24 (Fin.cases hαM24 (Fin.cases hωM24 (Fin.cases hUM24
              (Fin.cases hFM24 (fun i ↦ Fin.elim0 i))))))))))
        rw [(boundedRelHistoryCert_bounded.subst
          (![#7, #8, #9, #3, #2, #1, #0] : Fin 7 → Semiterm ℒₛₑₜP Empty 10)).evalInSetWithPred_iff
          (A := A) hM24Trans _ Empty.elim hEnv (fun i ↦ Empty.elim i), evalAmbientWithPred_subst]
        have hSub : (fun i : Fin 7 ↦ Semiterm.val (setWithPredStructure A)
            ![h', Y, sβ, β, p, newRow, α, (ω : V), cumulativeHierarchy (ω : V),
              allClosedInternalFormulas V] Empty.elim (![#7, #8, #9, #3, #2, #1, #0] i)) =
            ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, β, sβ, Y, h'] := by
          funext i; fin_cases i <;> rfl
        rw [hSub, evalAmbientWithPred_boundedRelHistoryCert_iff]
        simp only [and_assoc]
        rfl
      rw [hEval, mem_canonicalRelHistory]
      constructor
      · rintro ⟨β, hβsα, rfl⟩
        rcases mem_succ_iff.mp hβsα with hEq | hβα
        · exact Or.inl (by simp [newRow, hEq])
        · right
          have hβ : IsOrdinal β := hα.of_mem hβα
          have hsβM24 : succ β ∈ M24 :=
            hM24Trans.transitive α hαM24 (succ β) (hLimα.succ_mem hβα)
          have hYM24 : relativeConstructibleHierarchy A β ∈ M24 :=
            relativeConstructibleHierarchy_advance_mono A hα (show 0 ≤ 24 by decide) _
              (relativeConstructibleHierarchy_mem_of_mem A hα hβα)
          exact ⟨β, hβα, succ β, hsβM24, relativeConstructibleHierarchy A β, hYM24,
            canonicalRelHistory A β, hPrevMem β hβα, hβ, rfl, rfl, rfl,
            kpair_mem_canonicalRelHistory.mpr ⟨mem_succ_self β, rfl⟩⟩
      · rintro (rfl | ⟨β, hβα, _, _, _, _, _, _, _, rfl, rfl, rfl, hpPrev⟩)
        · exact ⟨α, mem_succ_self α, rfl⟩
        · obtain ⟨γ, hγsβ, rfl⟩ := mem_canonicalRelHistory.mp hpPrev
          have hγα : γ ∈ α := hα.transitive (succ β) (hLimα.succ_mem hβα) γ hγsβ
          exact ⟨γ, mem_succ_iff.mpr (Or.inr hγα), rfl⟩
  exact hAll ⟨α, hα⟩ hωα

/-! ### Exact `Π₂` Limit-Stage Characterization Theorem -/

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem kpair_mem_transitive_components {M x y : V} (hM : IsTransitive M)
    (h : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hD : ({x, y} : V) ∈ M := hM.transitive _ h _ (by simp [SetTheory.kpair])
  exact ⟨hM.transitive _ hD _ (by simp [pair_eq_doubleton]),
    hM.transitive _ hD _ (by simp [pair_eq_doubleton])⟩

private theorem not_mem_cumulativeHierarchy_of_omega_subset {α n : V}
    (hωα : (ω : V) ⊆ α) (hn : n ∈ (ω : V)) : α ∉ cumulativeHierarchy n := by
  intro hMem
  have hSub : (ω : V) ⊆ cumulativeHierarchy n :=
    subset_trans hωα ((cumulativeHierarchy_isTransitive (IsOrdinal.nat hn)).transitive α hMem)
  exact (isFinite_cumulativeHierarchy_of_mem_omega hn).not_cardLE_of_omega_subset
    (subset_refl (ω : V)) (cardLE_of_subset hSub)

/-- **Main `Π₂` Characterization Theorem for `L[A]`:**
A nonempty transitive set `M` satisfies the strict `Π₂` sentence `relativeConstructibleLimitSentence`
in `(M, ∈, A ∩ M)` if and only if `M = L_δ[A]` for some limit ordinal `δ`. -/
theorem setWithPredModelsSentence_relativeConstructibleLimitSentence_iff (A : V) {M : V}
    (hM : IsTransitive M) (hNe : IsNonempty M) :
    setWithPredModelsSentence M A relativeConstructibleLimitSentence ↔
      ∃ δ : V, IsLimitOrdinal δ ∧ M = relativeConstructibleHierarchy A δ := by
  have hBody1 (y v : V) :
      evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody1 ↔
        ∃ m R c, y = ⟨m, ⟨R, c⟩ₖ⟩ₖ ∧
          V ⊧/![m, R, c] boundedCumulativeFiniteChain ∧
          ∃ n ∈ m, ∃ sn ∈ m, sn = succ n ∧ ∃ X ∈ R, ⟨n, X⟩ₖ ∈ c ∧ v ∈ X := by
    have hSubC (R c m rc : V) :
        (fun i : Fin 3 ↦ Semiterm.val (setWithPredStructure A) ![R, c, m, rc, y, v] Empty.elim
          (![#2, #0, #1] i)) = ![m, R, c] := by
      funext i; fin_cases i <;> rfl
    simp only [relativeConstructibleLimitBody1, evalAmbientWithPred_predUnpackKPair,
      evalAmbientWithPred_and, evalAmbientWithPred_subst, evalAmbientWithPred_liftSetPred,
      evalAmbientWithPred_predMembershipBex, evalAmbientWithPred_rel_mem,
      eval_boundedInsertGraph_iff, eval_boundedPairMemGraph_iff, Semiterm.val_bvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, hSubC, SetTheory.succ]
    constructor
    · rintro ⟨m, rc, hy, R, c, rfl, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
      exact ⟨m, R, c, hy, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
    · rintro ⟨m, R, c, hy, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
      exact ⟨m, ⟨R, c⟩ₖ, hy, R, c, rfl, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
  have hBody2 (y v : V) :
      evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody2 ↔
        ∃ w U F α sα Y h sv Yv hv,
          y = ⟨⟨w, ⟨U, F⟩ₖ⟩ₖ, ⟨⟨α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ⟩ₖ, ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∧
          w = (ω : V) ∧ U = cumulativeHierarchy (ω : V) ∧ F = allClosedInternalFormulas V ∧
          IsOrdinal α ∧ sα = succ α ∧ Y = relativeConstructibleHierarchy A α ∧
          h = canonicalRelHistory A α ∧ v ∈ Y ∧
          (IsOrdinal v →
            sv = succ v ∧ Yv = relativeConstructibleHierarchy A v ∧ hv = canonicalRelHistory A v) := by
    have hSubW (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 1 ↦ Semiterm.val (setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14] i)) = ![w] := by
      funext i; fin_cases i; rfl
    have hSubU (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 2 ↦ Semiterm.val (setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12] i)) = ![w, U] := by
      funext i; fin_cases i <;> rfl
    have hSubF (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 3 ↦ Semiterm.val (setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12, #13] i)) = ![w, U, F] := by
      funext i; fin_cases i <;> rfl
    have hSubH1 (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 7 ↦ Semiterm.val (setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12, #13, #8, #6, #4, #5] i)) = ![w, U, F, α, sα, Y, h] := by
      funext i; fin_cases i <;> rfl
    have hSubOrdV (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 1 ↦ Semiterm.val (standardStructure V)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#19] i)) = ![v] := by
      funext i; fin_cases i; rfl
    have hSubH2 (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 7 ↦ Semiterm.val (setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12, #13, #19, #2, #0, #1] i)) = ![w, U, F, v, sv, Yv, hv] := by
      funext i; fin_cases i <;> rfl
    simp only [relativeConstructibleLimitBody2, evalAmbientWithPred_predUnpackKPair,
      evalAmbientWithPred_and, evalAmbientWithPred_imp, evalAmbientWithPred_subst,
      evalAmbientWithPred_liftSetPred, evalAmbientWithPred_rel_mem, Semiformula.eval_substs,
      Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      hSubW, hSubU, hSubF, hSubH1, hSubOrdV, hSubH2, eval_boundedOmega_iff]
    constructor
    · rintro ⟨setup, data, hy, w, uf, rfl, U, F, rfl, wit, self, rfl, α, p₁, rfl,
        sα, p₂, rfl, Y, h, rfl, sv, p₃, rfl, Yv, hv, rfl, rfl, hU, hF, hHist1, hvY, hImp⟩
      have hUEq : U = cumulativeHierarchy (ω : V) := (eval_boundedVOmega_iff U).mp hU
      subst hUEq
      have hFEq : F = allClosedInternalFormulas V := (eval_boundedAllClosedFormulas_iff F).mp hF
      subst hFEq
      obtain ⟨hα, hsα, hY, hh⟩ :=
        (evalAmbientWithPred_boundedRelHistoryCert_iff A α sα Y h).mp hHist1
      refine ⟨ω, cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
        α, sα, Y, h, sv, Yv, hv, hy, rfl, rfl, rfl, hα, hsα, hY, hh, hvY, ?_⟩
      intro hvOrd
      have hHist2 := hImp (by simpa [IsOrdinal.defined.iff] using hvOrd)
      obtain ⟨_, hsv, hYv, hhv⟩ :=
        (evalAmbientWithPred_boundedRelHistoryCert_iff A v sv Yv hv).mp hHist2
      exact ⟨hsv, hYv, hhv⟩
    · rintro ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hy, rfl, rfl, rfl, hα, hsα, hY, hh, hvY, hImp⟩
      refine ⟨⟨ω, ⟨cumulativeHierarchy (ω : V), allClosedInternalFormulas V⟩ₖ⟩ₖ,
        ⟨⟨α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ⟩ₖ, ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ⟩ₖ, hy,
        ω, ⟨cumulativeHierarchy (ω : V), allClosedInternalFormulas V⟩ₖ, rfl,
        cumulativeHierarchy (ω : V), allClosedInternalFormulas V, rfl,
        ⟨α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ⟩ₖ, ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ, rfl,
        α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ, rfl, sα, ⟨Y, h⟩ₖ, rfl, Y, h, rfl,
        sv, ⟨Yv, hv⟩ₖ, rfl, Yv, hv, rfl,
        rfl, (eval_boundedVOmega_iff _).mpr rfl, (eval_boundedAllClosedFormulas_iff _).mpr rfl,
        (evalAmbientWithPred_boundedRelHistoryCert_iff A α sα Y h).mpr ⟨hα, hsα, hY, hh⟩,
        hvY, ?_⟩
      intro hvOrd
      have hvO : IsOrdinal v := by simpa [IsOrdinal.defined.iff] using hvOrd
      obtain ⟨hsv, hYv, hhv⟩ := hImp hvO
      exact (evalAmbientWithPred_boundedRelHistoryCert_iff A v sv Yv hv).mpr ⟨hvO, hsv, hYv, hhv⟩
  have hSentence :
      setWithPredModelsSentence M A relativeConstructibleLimitSentence ↔
        ∀ v ∈ M, ∃ y ∈ M,
          evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody1 ∨
          evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody2 := by
    simp only [setWithPredModelsSentence, relativeConstructibleLimitSentence,
      evalInSetWithPred_all, evalInSetWithPred_exs]
    refine forall₂_congr fun v hvM ↦ exists_congr fun y ↦ and_congr_right fun hyM ↦ ?_
    have hAbs := (relativeConstructibleLimitBody1_bounded.or
      relativeConstructibleLimitBody2_bounded).evalInSetWithPred_iff
      (A := A) hM ![y, v] Empty.elim (Fin.cases hyM (Fin.cases hvM (fun i ↦ Fin.elim0 i)))
      (fun i ↦ Empty.elim i)
    simpa [evalAmbientWithPred_or] using hAbs
  rw [hSentence]
  constructor
  · intro hSat
    by_cases hωM : (ω : V) ∈ M
    · -- Case `ω ∈ M`: prove `IsRelativeConstructibleStageClosed A M`.
      have hClosed : IsRelativeConstructibleStageClosed A M := by
        refine ⟨?_, ?_⟩
        · -- First deduce `V_ω ∈ M` by applying `hSat` to `ω ∈ M`.
          have hVωM : cumulativeHierarchy (ω : V) ∈ M := by
            obtain ⟨y, hyM, h1 | h2⟩ := hSat (ω : V) hωM
            · obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hωX⟩ := (hBody1 y ω).mp h1
              obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
              have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
              have hXEq : X = cumulativeHierarchy n :=
                (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
              exact (not_mem_cumulativeHierarchy_of_omega_subset (subset_refl _) hnω
                (hXEq ▸ hωX)).elim
            · obtain ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hyEq, rfl, rfl, _, _, _, _, _, _, _⟩ :=
                (hBody2 y ω).mp h2
              have hSetupM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).1
              have hUFM := (kpair_mem_transitive_components hM hSetupM).2
              exact (kpair_mem_transitive_components hM hUFM).1
          intro α hαM hα
          by_cases hαω : α ∈ (ω : V)
          · rw [relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hαω]
            have hStageVω : cumulativeHierarchy α ∈ cumulativeHierarchy (ω : V) :=
              (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr
                ⟨succ α, ω_succ_closed hαω,
                  by rw [cumulativeHierarchy_succ hα]; exact mem_power_iff.mpr (subset_refl _)⟩
            exact hM.transitive _ hVωM _ hStageVω
          · have hωα : (ω : V) ⊆ α := by
              letI := hα
              rcases IsOrdinal.mem_trichotomy (α := α) (β := (ω : V)) with h1 | rfl | h3
              · exact (hαω h1).elim
              · exact subset_refl _
              · exact hα.transitive (ω : V) h3
            obtain ⟨y, hyM, h1 | h2⟩ := hSat α hαM
            · obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hαX⟩ := (hBody1 y α).mp h1
              obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
              have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
              have hXEq : X = cumulativeHierarchy n :=
                (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
              exact (not_mem_cumulativeHierarchy_of_omega_subset hωα hnω (hXEq ▸ hαX)).elim
            · obtain ⟨w, U, F, β, sβ, Y, h, sv, Yv, hv, hyEq, _, _, _, _, _, _, _, _, hImp⟩ :=
                (hBody2 y α).mp h2
              obtain ⟨_, hYvEq, _⟩ := hImp hα
              have hDataM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).2
              have hSelfM := (kpair_mem_transitive_components hM hDataM).2
              have hP3M := (kpair_mem_transitive_components hM hSelfM).2
              have hYvM := (kpair_mem_transitive_components hM hP3M).1
              exact hYvEq ▸ hYvM
        · intro x hxM
          obtain ⟨y, hyM, h1 | h2⟩ := hSat x hxM
          · obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hxX⟩ := (hBody1 y x).mp h1
            obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
            have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
            have hXEq : X = relativeConstructibleHierarchy A n := by
              rw [relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hnω]
              exact (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
            exact ⟨n, hM.transitive (ω : V) hωM n hnω, IsOrdinal.nat hnω, hXEq ▸ hxX⟩
          · obtain ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hyEq, _, _, _, hα, _, rfl, _, hxY, _⟩ :=
              (hBody2 y x).mp h2
            have hDataM : (⟨⟨α, ⟨sα, ⟨relativeConstructibleHierarchy A α, h⟩ₖ⟩ₖ⟩ₖ,
                ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ⟩ₖ : V) ∈ M :=
              (kpair_mem_transitive_components hM (hyEq ▸ hyM)).2
            have hWitM : (⟨α, ⟨sα, ⟨relativeConstructibleHierarchy A α, h⟩ₖ⟩ₖ⟩ₖ : V) ∈ M :=
              (kpair_mem_transitive_components hM hDataM).1
            have hαM : α ∈ M := (kpair_mem_transitive_components hM hWitM).1
            exact ⟨α, hαM, hα, hxY⟩
      exact hClosed.exists_limit_of_nonempty hM (ne_empty_iff_isNonempty.mpr hNe)
    · -- Case `ω ∉ M`: `θ₂` is impossible, so `M = V_ω = L_ω[A]`.
      have hOnly1 : ∀ v ∈ M, ∃ y ∈ M,
          evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody1 := by
        intro v hvM
        obtain ⟨y, hyM, h1 | h2⟩ := hSat v hvM
        · exact ⟨y, hyM, h1⟩
        · obtain ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hyEq, rfl, _, _, _, _, _, _, _, _⟩ :=
            (hBody2 y v).mp h2
          have hSetupM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).1
          exact (hωM (kpair_mem_transitive_components hM hSetupM).1).elim
      have hEmptyM : (∅ : V) ∈ M := by
        letI : IsNonempty M := hNe
        obtain ⟨e, heM, heDisj⟩ := foundation M
        have he0 : e = ∅ := by
          apply mem_ext; intro z
          refine ⟨fun hze ↦ ?_, fun h ↦ (not_mem_empty h).elim⟩
          exact (heDisj z (hM.transitive e heM z hze) hze).elim
        exact he0 ▸ heM
      have hSubVω : M ⊆ cumulativeHierarchy (ω : V) := by
        intro v hvM
        obtain ⟨y, _, h1⟩ := hOnly1 v hvM
        obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hvX⟩ := (hBody1 y v).mp h1
        obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
        have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
        have hXEq : X = cumulativeHierarchy n :=
          (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
        exact (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr ⟨n, hnω, hXEq ▸ hvX⟩
      have hAllVn : ∀ k ∈ (ω : V), cumulativeHierarchy k ∈ M := by
        apply naturalNumber_induction (P := fun k ↦ cumulativeHierarchy k ∈ M) (by definability)
        · rw [cumulativeHierarchy_zero]; exact hEmptyM
        · intro k hk ih
          obtain ⟨y, hyM, h1⟩ := hOnly1 (cumulativeHierarchy k) ih
          obtain ⟨m, R, c, hyEq, hChain, n, hnm, sn, hsnm, rfl, X, _, hRow, hkX⟩ :=
            (hBody1 y (cumulativeHierarchy k)).mp h1
          obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
          have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
          have hXEq : X = cumulativeHierarchy n :=
            (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
          rw [hXEq] at hkX
          have hkn : k ∈ n := by
            letI := IsOrdinal.nat hk
            letI := IsOrdinal.nat hnω
            rcases IsOrdinal.mem_trichotomy (α := k) (β := n) with h1 | rfl | h3
            · exact h1
            · exact (mem_irrefl _ hkX).elim
            · exact (mem_irrefl _
                (cumulativeHierarchy_mono (IsOrdinal.nat hnω) (IsOrdinal.nat hk)
                  ((IsOrdinal.nat hk).transitive n h3) _ hkX)).elim
          have hsksn : succ k ∈ succ n := by
            letI := IsOrdinal.nat (ω_succ_closed hk)
            letI := IsOrdinal.nat hnω
            rcases IsOrdinal.mem_trichotomy (α := succ k) (β := n) with h1 | h2 | h3
            · exact mem_succ_iff.mpr (Or.inr h1)
            · exact mem_succ_iff.mpr (Or.inl h2)
            · exfalso
              rcases mem_succ_iff.mp h3 with hEq | hnk
              · exact mem_irrefl k (hEq ▸ hkn)
              · exact mem_irrefl n ((IsOrdinal.nat hnω).transitive k hkn n hnk)
          have hskm : succ k ∈ m := (IsOrdinal.nat hm).transitive (succ n) hsnm (succ k) hsksn
          have hVskR : cumulativeHierarchy (succ k) ∈ R := by
            rw [← hVals (succ k) hskm]
            exact range_subset_of_mem_function hc _ (value_mem_range hc hskm)
          have hRCM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).2
          have hRM := (kpair_mem_transitive_components hM hRCM).1
          exact hM.transitive R hRM _ hVskR
      have hSupVω : cumulativeHierarchy (ω : V) ⊆ M := by
        intro x hx
        obtain ⟨k, hk, hxk⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
        exact hM.transitive _ (hAllVn k hk) x hxk
      refine ⟨ω, isLimitOrdinal_omega, ?_⟩
      rw [relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy]
      exact subset_antisymm hSubVω hSupVω
  · rintro ⟨δ, hδ, rfl⟩
    by_cases hδω : δ = (ω : V)
    · subst hδω
      rw [relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy]
      intro v hv
      obtain ⟨n, hn, hvn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hv
      let m := succ (succ n)
      have hm : m ∈ (ω : V) := ω_succ_closed (ω_succ_closed hn)
      have h0m : (0 : V) ∈ m := by
        letI := IsOrdinal.nat hm
        rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := m) with h1 | h2 | h3
        · exact h1
        · have hMem : succ n ∈ (∅ : V) := by rw [← zero_def, h2]; exact mem_succ_self (succ n)
          exact (not_mem_empty hMem).elim
        · rw [zero_def] at h3; exact (not_mem_empty h3).elim
      obtain ⟨hcHF, hRHF⟩ := cumulativeFiniteChain_mem_vOmega hm
      have hClosed := constructibleHierarchy_limit_godelClosed (isLimitOrdinal_omega (V := V))
      rw [constructibleHierarchy_omega_eq_cumulativeHierarchy] at hClosed
      let y : V := ⟨m, ⟨range (cumulativeFiniteChain m), cumulativeFiniteChain m⟩ₖ⟩ₖ
      have hyHF : y ∈ cumulativeHierarchy (ω : V) :=
        hClosed.kpair (mem_cumulativeHierarchy_omega_of_mem_omega hm) (hClosed.kpair hRHF hcHF)
      refine ⟨y, hyHF, Or.inl ((hBody1 y v).mpr ?_)⟩
      have hnm : n ∈ m := mem_succ_iff.mpr (Or.inr (mem_succ_self n))
      have hsnm : succ n ∈ m := mem_succ_self (succ n)
      have hRow : ⟨n, cumulativeHierarchy n⟩ₖ ∈ cumulativeFiniteChain m :=
        kpair_mem_classFunctionRestriction.mpr ⟨hnm, rfl⟩
      exact ⟨m, range (cumulativeFiniteChain m), cumulativeFiniteChain m, rfl,
        cumulativeFiniteChain_satisfies hm h0m, n, hnm, succ n, hsnm, rfl,
        cumulativeHierarchy n, mem_range_of_kpair_mem hRow, hRow, hvn⟩
    · -- Limit ordinal `δ > ω`: `ω ∈ δ`, so `θ₂` is witnessed inside `L_δ[A]`.
      have hωδ : (ω : V) ∈ δ := by
        letI := hδ.1
        rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := δ) with h1 | h2 | h3
        · exact h1
        · exact (hδω h2.symm).elim
        · exact (mem_irrefl δ (hδ.omega_subset δ h3)).elim
      have hKPairLimit : ∀ {x z : V}, x ∈ relativeConstructibleHierarchy A δ →
          z ∈ relativeConstructibleHierarchy A δ →
          (⟨x, z⟩ₖ : V) ∈ relativeConstructibleHierarchy A δ := by
        intro x z hx hz
        obtain ⟨α₁, hα₁, hx₁⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hx
        obtain ⟨α₂, hα₂, hz₂⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hz
        let μ := α₁ ∪ α₂
        have hμδ : μ ∈ δ := by
          letI := hδ.1.of_mem hα₁
          letI := hδ.1.of_mem hα₂
          rcases IsOrdinal.mem_trichotomy (α := α₁) (β := α₂) with h1 | rfl | h3
          · have hEqU : α₁ ∪ α₂ = α₂ := by
              apply mem_ext; intro t
              simp only [mem_union_iff]
              exact ⟨fun h ↦ h.elim ((hδ.1.of_mem hα₂).transitive α₁ h1 t) id, Or.inr⟩
            show α₁ ∪ α₂ ∈ δ
            rw [hEqU]; exact hα₂
          · simpa [μ] using hα₁
          · have hEqU : α₁ ∪ α₂ = α₁ := by
              apply mem_ext; intro t
              simp only [mem_union_iff]
              exact ⟨fun h ↦ h.elim id ((hδ.1.of_mem hα₁).transitive α₂ h3 t), Or.inl⟩
            show α₁ ∪ α₂ ∈ δ
            rw [hEqU]; exact hα₁
        have hμ : IsOrdinal μ := hδ.1.of_mem hμδ
        have hxμ := relativeConstructibleHierarchy_mono A (hδ.1.of_mem hα₁) hμ
          (subset_union_left α₁ α₂) x hx₁
        have hzμ := relativeConstructibleHierarchy_mono A (hδ.1.of_mem hα₂) hμ
          (subset_union_right α₁ α₂) z hz₂
        exact (mem_relativeConstructibleHierarchy_limit A hδ).mpr
          ⟨constructibleStageAdvance μ 2, constructibleStageAdvance_mem_limit hδ hμδ 2,
            kpair_mem_relativeConstructibleHierarchy_advance_two A hμ hxμ hzμ⟩
      have hHistMem : ∀ β ∈ δ, canonicalRelHistory A β ∈ relativeConstructibleHierarchy A δ := by
        intro β hβδ
        have hβ : IsOrdinal β := hδ.1.of_mem hβδ
        by_cases hβω : β ∈ (ω : V)
        · exact (mem_relativeConstructibleHierarchy_limit A hδ).mpr
            ⟨constructibleStageAdvance (ω : V) 24, constructibleStageAdvance_mem_limit hδ hωδ 24,
              canonicalRelHistory_mem_omega_advance_24 A hβω⟩
        · have hωβ : (ω : V) ⊆ β := by
            letI := hβ
            rcases IsOrdinal.mem_trichotomy (α := β) (β := (ω : V)) with h1 | rfl | h3
            · exact (hβω h1).elim
            · exact subset_refl _
            · exact hβ.transitive (ω : V) h3
          exact (mem_relativeConstructibleHierarchy_limit A hδ).mpr
            ⟨constructibleStageAdvance β 25, constructibleStageAdvance_mem_limit hδ hβδ 25,
              canonicalRelHistory_mem_advance_25 A hβ hωβ⟩
      have hωMem : (ω : V) ∈ relativeConstructibleHierarchy A δ :=
        ordinal_subset_relativeConstructibleHierarchy A hδ.1 (ω : V) hωδ
      have hUMem : cumulativeHierarchy (ω : V) ∈ relativeConstructibleHierarchy A δ := by
        rw [← relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy A]
        exact relativeConstructibleHierarchy_mem_of_mem A hδ.1 hωδ
      have hFMem : allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A δ :=
        (mem_relativeConstructibleHierarchy_limit A hδ).mpr
          ⟨succ (ω : V), hδ.succ_mem hωδ,
            allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ A⟩
      have hEmptyMem : (∅ : V) ∈ relativeConstructibleHierarchy A δ := by
        rw [← zero_def]
        exact ordinal_subset_relativeConstructibleHierarchy A hδ.1 0
          (hδ.omega_subset 0 zero_mem_ω)
      intro v hv
      obtain ⟨α, hαδ, hvα⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hv
      have hα : IsOrdinal α := hδ.1.of_mem hαδ
      let sv : V := by classical exact if IsOrdinal v then succ v else ∅
      let Yv : V := by classical exact if IsOrdinal v then relativeConstructibleHierarchy A v else ∅
      let hvH : V := by classical exact if IsOrdinal v then canonicalRelHistory A v else ∅
      have hSelfMem : sv ∈ relativeConstructibleHierarchy A δ ∧
          Yv ∈ relativeConstructibleHierarchy A δ ∧ hvH ∈ relativeConstructibleHierarchy A δ := by
        by_cases hvOrd : IsOrdinal v
        · have hvδ : v ∈ δ :=
            (ordinal_mem_relativeConstructibleHierarchy_iff A hδ.1 hvOrd).mp hv
          refine ⟨?_, ?_, ?_⟩
          · simp only [sv, if_pos hvOrd]
            exact ordinal_subset_relativeConstructibleHierarchy A hδ.1 _ (hδ.succ_mem hvδ)
          · simp only [Yv, if_pos hvOrd]
            exact relativeConstructibleHierarchy_mem_of_mem A hδ.1 hvδ
          · simp only [hvH, if_pos hvOrd]
            exact hHistMem v hvδ
        · simp only [sv, Yv, hvH, if_neg hvOrd]
          exact ⟨hEmptyMem, hEmptyMem, hEmptyMem⟩
      let y : V :=
        ⟨⟨(ω : V), ⟨cumulativeHierarchy (ω : V), allClosedInternalFormulas V⟩ₖ⟩ₖ,
          ⟨⟨α, ⟨succ α, ⟨relativeConstructibleHierarchy A α, canonicalRelHistory A α⟩ₖ⟩ₖ⟩ₖ,
            ⟨sv, ⟨Yv, hvH⟩ₖ⟩ₖ⟩ₖ⟩ₖ
      have hyMem : y ∈ relativeConstructibleHierarchy A δ :=
        hKPairLimit (hKPairLimit hωMem (hKPairLimit hUMem hFMem))
          (hKPairLimit
            (hKPairLimit (ordinal_subset_relativeConstructibleHierarchy A hδ.1 α hαδ)
              (hKPairLimit (ordinal_subset_relativeConstructibleHierarchy A hδ.1 (succ α)
                  (hδ.succ_mem hαδ))
                (hKPairLimit (relativeConstructibleHierarchy_mem_of_mem A hδ.1 hαδ)
                  (hHistMem α hαδ))))
            (hKPairLimit hSelfMem.1 (hKPairLimit hSelfMem.2.1 hSelfMem.2.2)))
      refine ⟨y, hyMem, Or.inr ((hBody2 y v).mpr ?_)⟩
      refine ⟨ω, cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
        α, succ α, relativeConstructibleHierarchy A α, canonicalRelHistory A α,
        sv, Yv, hvH, rfl, rfl, rfl, rfl, hα, rfl, rfl, rfl, hvα, ?_⟩
      intro hvOrd
      simp [sv, Yv, hvH, hvOrd]

end Semantics

end LO.FirstOrder.SetTheory
