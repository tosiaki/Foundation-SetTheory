module

public import Foundation.FirstOrder.SetTheory.RelativeConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthVerification

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Pure `ℒₛₑₜ` `Δ₀` Building Blocks for the `Π₂` Limit-Stage Characterization

Every formula defined in this file is strictly membership-bounded (`IsMembershipBounded`)
in the pure set language `ℒₛₑₜ`. They certify:
1. `boundedOmega`: `w = ω`;
2. `boundedFinitePowerStep` and `boundedCumulativeFiniteChain`: finite prefixes of `V_n`;
3. `boundedVOmega`: `U = V_ω`;
4. `boundedAllClosedFormulas`: `F = {⟨n, p⟩ₖ | IsInternalSetFormula ∅ n p}`;
5. `boundedFullAssignments`: `T = internalFiniteAssignments N`;
6. `boundedDefFromTruthFamily`: `D = {B ∈ definablePowerSet N | B ⊆ M}` extracted from a
   certified truth family `(F, U, T, W, H)` on `N`. -/

/-- Bounded characterization of `ω`: a nonempty limit ordinal all of whose members are
`0` or a successor. -/
def boundedOmega : Semisentence ℒₛₑₜ 1 :=
  IsOrdinal.dfn ⋏
    (membershipBex #0 ⊤ ⋏
      (membershipBall #0 (membershipBex #1 (boundedInsertGraph #0 #1 #1)) ⋏
        membershipBall #0 (boundedZeroOrSuccessorGraph #0)))

theorem boundedOmega_membershipBounded : IsMembershipBounded boundedOmega :=
  .and isOrdinal_membershipBounded
    (.and (.bex #0 .verum)
      (.and (.ball #0 (.bex #1 (boundedInsertGraph_membershipBounded _ _ _)))
        (.ball #0 (boundedZeroOrSuccessorGraph_membershipBounded #0))))

/-- Bounded characterization of `P = ℘ X` for internally finite `X`:
`∀ z ∈ P, z ⊆ X`, `∅ ∈ P`, and `∀ z ∈ P, ∀ a ∈ X, insert a z ∈ P`.
Argument order: `(P, X) = (#0, #1)`. -/
def boundedFinitePowerStep : Semisentence ℒₛₑₜ 2 :=
  membershipBall #0 (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #3])) ⋏
    (membershipBex #0 (membershipBall #0 ⊥) ⋏
      membershipBall #0 (membershipBall #2 (membershipBex #2 (boundedInsertGraph #0 #1 #2))))

theorem boundedFinitePowerStep_membershipBounded :
    IsMembershipBounded boundedFinitePowerStep :=
  .and (.ball #0 (.ball #0 (.rel _ _)))
    (.and (.bex #0 (.ball #0 .falsum))
      (.ball #0 (.ball #2 (.bex #2 (boundedInsertGraph_membershipBounded _ _ _)))))

/-- Bounded check that `c ∈ R ^ m` with `m ∈ ω`, `0 ∈ m`, `c ‘ 0 = ∅`, and each
successor step satisfies `boundedFinitePowerStep`.
Argument order: `(m, R, c) = (#0, #1, #2)`. -/
def boundedCumulativeFiniteChain : Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #0 ⋏
    (boundedFunctionGraph #2 #0 #1 ⋏
      (membershipBex #0 (boundedNumeralGraph 0 #0 ⋏
        membershipBex #2 (boundedNumeralGraph 0 #0 ⋏ boundedPairMemGraph #4 #1 #0)) ⋏
        membershipBall #0 (membershipBall #1 (membershipBall #3 (membershipBall #4
          ((boundedInsertGraph #2 #3 #3 ⋏
            (boundedPairMemGraph #6 #3 #1 ⋏ boundedPairMemGraph #6 #2 #0)) ➝
              boundedFinitePowerStep.subst ![#0, #1]))))))

theorem boundedCumulativeFiniteChain_membershipBounded :
    IsMembershipBounded boundedCumulativeFiniteChain :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.and (.bex #0 (.and (boundedNumeralGraph_membershipBounded _ _)
          (.bex #2 (.and (boundedNumeralGraph_membershipBounded _ _)
            (boundedPairMemGraph_membershipBounded _ _ _)))))
        (.ball #0 (.ball #1 (.ball #3 (.ball #4
          ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
            (.and (boundedPairMemGraph_membershipBounded _ _ _)
              (boundedPairMemGraph_membershipBounded _ _ _))).imp
            (boundedFinitePowerStep_membershipBounded.subst _))))))))

/-- Bounded characterization of `U = V_ω` given `w = ω`.
Argument order: `(w, U) = (#0, #1)`. -/
def boundedVOmega : Semisentence ℒₛₑₜ 2 :=
  membershipBall #1
    (membershipBex #1 (membershipBex #3 (membershipBex #4 (membershipBex #2 (membershipBex #2
      (boundedCumulativeFiniteChain.subst ![#4, #3, #2] ⋏
        (boundedPairMemGraph #2 #1 #0 ⋏ .rel Language.Set.Rel.mem ![#5, #0]))))))) ⋏
  membershipBall #0
    (membershipBex #1 (membershipBex #3 (membershipBex #4 (membershipBex #1
      (boundedInsertGraph #3 #4 #4 ⋏
        (boundedCumulativeFiniteChain.subst ![#3, #2, #1] ⋏
          (boundedPairMemGraph #1 #4 #0 ⋏
            membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #7]))))))))

theorem boundedVOmega_membershipBounded : IsMembershipBounded boundedVOmega :=
  .and (.ball #1 (.bex #1 (.bex #3 (.bex #4 (.bex #2 (.bex #2
      (.and (boundedCumulativeFiniteChain_membershipBounded.subst _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _) (.rel _ _)))))))))
    (.ball #0 (.bex #1 (.bex #3 (.bex #4 (.bex #1
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedCumulativeFiniteChain_membershipBounded.subst _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (.ball #0 (.rel _ _))))))))))

/-- Bounded closure of `F` under atomic formulas (`polarity = 0` for `rel`, `1` for `nrel`).
Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulasAtomClosed (polarity : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (membershipBall #1
    ((boundedNumeralGraph 0 #0 ⋎ boundedNumeralGraph 1 #0) ➝
      membershipBall #1 (membershipBall #2
        (membershipBex #5 (membershipBex #6 (membershipBex #7
          (boundedTaggedKPairGraph 0 #2 #4 ⋏
            (boundedTaggedKPairGraph 0 #1 #3 ⋏
              (boundedInternalSetAtomGraph polarity #0 #5 #2 #1 ⋏
                boundedPairMemGraph #9 #6 #0)))))))))

private theorem boundedAllClosedFormulasAtomClosed_bounded (polarity : ℕ) :
    IsMembershipBounded (boundedAllClosedFormulasAtomClosed polarity) :=
  .ball #0 (.ball #1
    ((IsMembershipBounded.or (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _)).imp
      (.ball #1 (.ball #2 (.bex #5 (.bex #6 (.bex #7
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
              (boundedPairMemGraph_membershipBounded _ _ _)))))))))))

/-- Bounded closure of `F` under binary connectives (`tag = 4` for `and`, `5` for `or`).
Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulasBinaryClosed (tag : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (membershipBall #2 (membershipBall #3
    ((boundedPairMemGraph #5 #2 #1 ⋏ boundedPairMemGraph #5 #2 #0) ➝
      membershipBex #4
        (boundedInternalSetBinaryGraph tag #0 #2 #1 ⋏ boundedPairMemGraph #6 #3 #0))))

private theorem boundedAllClosedFormulasBinaryClosed_bounded (tag : ℕ) :
    IsMembershipBounded (boundedAllClosedFormulasBinaryClosed tag) :=
  .ball #0 (.ball #2 (.ball #3
    ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _)).imp
      (.bex #4 (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))))

/-- Bounded closure of `F` under quantifiers (`tag = 6` for `all`, `7` for `exs`).
Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulasUnaryClosed (tag : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (membershipBall #1 (membershipBall #3
    ((boundedInsertGraph #1 #2 #2 ⋏ boundedPairMemGraph #5 #1 #0) ➝
      membershipBex #4
        (boundedTaggedKPairGraph tag #0 #1 ⋏ boundedPairMemGraph #6 #3 #0))))

private theorem boundedAllClosedFormulasUnaryClosed_bounded (tag : ℕ) :
    IsMembershipBounded (boundedAllClosedFormulasUnaryClosed tag) :=
  .ball #0 (.ball #1 (.ball #3
    ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _)).imp
      (.bex #4 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))))

/-- Bounded characterization of `F = {⟨n, p⟩ₖ | IsInternalSetFormula ∅ n p}` given
`w = ω` and `U = V_ω`. Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulas : Semisentence ℒₛₑₜ 3 :=
  membershipBex #1
    (boundedNumeralGraph 0 #0 ⋏ boundedInternalSetFormulaCertificate.subst ![#0, #3, #2]) ⋏
  (boundedAllClosedFormulasAtomClosed 0 ⋏
    (boundedAllClosedFormulasAtomClosed 1 ⋏
      (membershipBall #0 (membershipBex #2
        (boundedInternalSetVerumGraph #0 ⋏ boundedPairMemGraph #4 #1 #0)) ⋏
        (membershipBall #0 (membershipBex #2
          (boundedInternalSetFalsumGraph #0 ⋏ boundedPairMemGraph #4 #1 #0)) ⋏
          (boundedAllClosedFormulasBinaryClosed 4 ⋏
            (boundedAllClosedFormulasBinaryClosed 5 ⋏
              (boundedAllClosedFormulasUnaryClosed 6 ⋏
                boundedAllClosedFormulasUnaryClosed 7)))))))

theorem boundedAllClosedFormulas_membershipBounded :
    IsMembershipBounded boundedAllClosedFormulas :=
  .and (.bex #1 (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetFormulaCertificate_membershipBounded.subst _)))
    (.and (boundedAllClosedFormulasAtomClosed_bounded 0)
      (.and (boundedAllClosedFormulasAtomClosed_bounded 1)
        (.and (.ball #0 (.bex #2 (.and (boundedInternalSetVerumGraph_membershipBounded _)
            (boundedPairMemGraph_membershipBounded _ _ _))))
          (.and (.ball #0 (.bex #2 (.and (boundedInternalSetFalsumGraph_membershipBounded _)
              (boundedPairMemGraph_membershipBounded _ _ _))))
            (.and (boundedAllClosedFormulasBinaryClosed_bounded 4)
              (.and (boundedAllClosedFormulasBinaryClosed_bounded 5)
                (.and (boundedAllClosedFormulasUnaryClosed_bounded 6)
                  (boundedAllClosedFormulasUnaryClosed_bounded 7))))))))

/-- Bounded characterization of `T = internalFiniteAssignments N` given `w = ω`.
Argument order: `(w, N, T) = (#0, #1, #2)`. -/
def boundedFullAssignments : Semisentence ℒₛₑₜ 3 :=
  membershipBall #2 (membershipBex #1 (boundedFunctionGraph #1 #0 #3)) ⋏
    (membershipBex #2 (membershipBall #0 ⊥) ⋏
      membershipBall #0 (membershipBall #1 (membershipBall #4
        ((boundedInsertGraph #1 #2 #2 ⋏ boundedFunctionGraph #0 #2 #4) ➝
          membershipBall #4 (membershipBex #6
            (boundedAssignmentPrependWitness.subst ![#0, #6, #4, #1, #2, #3]))))))

theorem boundedFullAssignments_membershipBounded :
    IsMembershipBounded boundedFullAssignments :=
  .and (.ball #2 (.bex #1 (boundedFunctionGraph_membershipBounded _ _ _)))
    (.and (.bex #2 (.ball #0 .falsum))
      (.ball #0 (.ball #1 (.ball #4
        ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
          (boundedFunctionGraph_membershipBounded _ _ _)).imp
          (.ball #4 (.bex #6 (boundedAssignmentPrependWitness_membershipBounded.subst _))))))))

/-- Bounded check that for all `x ∈ N`, `x ∈ B ↔ ∃ w' ∈ S, w' = assignmentPrepend N n x v`.
Argument order: `(N, n, sn, v, S, B) = (#0, #1, #2, #3, #4, #5)`. -/
def boundedSliceMatchesSet : Semisentence ℒₛₑₜ 6 :=
  membershipBall #0
    ((.rel Language.Set.Rel.mem ![#0, #6]) ⭤
      membershipBex #5 (boundedAssignmentPrependWitness.subst ![#0, #2, #3, #1, #5, #4]))

theorem boundedSliceMatchesSet_membershipBounded :
    IsMembershipBounded boundedSliceMatchesSet :=
  .ball #0 ((IsMembershipBounded.rel _ _).iff
    (.bex #5 (boundedAssignmentPrependWitness_membershipBounded.subst _)))

/-- Bounded check that every `x ∈ N` satisfying `(S, v)` belongs to `M`.
Argument order: `(N, n, sn, v, S, M) = (#0, #1, #2, #3, #4, #5)`. -/
def boundedSliceSubsetCarrier : Semisentence ℒₛₑₜ 6 :=
  membershipBall #0
    (membershipBex #5 (boundedAssignmentPrependWitness.subst ![#0, #2, #3, #1, #5, #4]) ➝
      .rel Language.Set.Rel.mem ![#0, #6])

theorem boundedSliceSubsetCarrier_membershipBounded :
    IsMembershipBounded boundedSliceSubsetCarrier :=
  .ball #0 ((IsMembershipBounded.bex #5
    (boundedAssignmentPrependWitness_membershipBounded.subst _)).imp (.rel _ _))

/-- Bounded extraction of `D = {B ∈ definablePowerSet N | B ⊆ M}` from a certified truth
family `(F, U, T, W, H)` on `N`.
Argument order: `(w, U, F, M, N, T, W, H, D) = (#0, #1, #2, #3, #4, #5, #6, #7, #8)`. -/
def boundedDefFromTruthFamily : Semisentence ℒₛₑₜ 9 :=
  membershipBall #8
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #5]) ⋏
      membershipBex #1 (membershipBex #2 (membershipBex #4 (membershipBex #10 (membershipBex #10
        (boundedInsertGraph #3 #4 #4 ⋏
          (boundedNativeAssignmentTruthLookup.subst ![#13, #8, #3, #2, #1] ⋏
            (boundedFunctionGraph #0 #4 #10 ⋏
              boundedSliceMatchesSet.subst ![#10, #4, #3, #0, #1, #5])))))))) ⋏
  membershipBall #0 (membershipBall #1 (membershipBall #3 (membershipBall #9 (membershipBall #9
    ((boundedInsertGraph #3 #4 #4 ⋏
      (boundedNativeAssignmentTruthLookup.subst ![#12, #7, #3, #2, #1] ⋏
        (boundedFunctionGraph #0 #4 #9 ⋏
          boundedSliceSubsetCarrier.subst ![#9, #4, #3, #0, #1, #8]))) ➝
      membershipBex #13 (boundedSliceMatchesSet.subst ![#10, #5, #4, #1, #2, #0]))))))

theorem boundedDefFromTruthFamily_membershipBounded :
    IsMembershipBounded boundedDefFromTruthFamily :=
  .and (.ball #8 (.and (.ball #0 (.rel _ _))
      (.bex #1 (.bex #2 (.bex #4 (.bex #10 (.bex #10
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
            (.and (boundedFunctionGraph_membershipBounded _ _ _)
              (boundedSliceMatchesSet_membershipBounded.subst _)))))))))))
    (.ball #0 (.ball #1 (.ball #3 (.ball #9 (.ball #9
      ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
          (.and (boundedFunctionGraph_membershipBounded _ _ _)
            (boundedSliceSubsetCarrier_membershipBounded.subst _)))).imp
        (.bex #13 (boundedSliceMatchesSet_membershipBounded.subst _))))))))

/-! ### Soundness and Completeness of the Pure `ℒₛₑₜ` `Δ₀` Components -/

section Semantics

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Canonical finite cumulative chain `k ↦ V_k` on `m ∈ ω`. -/
noncomputable def cumulativeFiniteChain (m : V) : V :=
  classFunctionRestriction cumulativeHierarchy cumulativeHierarchy.definable m

/-- Canonical set of all closed internal set-language formulas `{⟨n, p⟩ₖ | IsInternalSetFormula ∅ n p}`. -/
noncomputable def allClosedInternalFormulas (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : V :=
  sep ((ω : V) ×ˢ cumulativeHierarchy (ω : V))
    (fun z ↦ IsInternalSetFormula (∅ : V) (kpair.π₁ z) (kpair.π₂ z))
    (Language.DefinableRel₃.comp (P := IsInternalSetFormula)
      (Language.DefinableFunction.const (∅ : V))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0)))

@[simp] theorem mem_allClosedInternalFormulas {z : V} :
    z ∈ allClosedInternalFormulas V ↔
      ∃ n p : V, z = ⟨n, p⟩ₖ ∧ IsInternalSetFormula (∅ : V) n p := by
  rw [allClosedInternalFormulas, mem_sep_iff]
  constructor
  · rintro ⟨hz, hf⟩
    obtain ⟨n, _, p, _, rfl⟩ := mem_prod_iff.mp hz
    exact ⟨n, p, rfl, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hf⟩
  · rintro ⟨n, p, rfl, hf⟩
    exact ⟨kpair_mem_iff.mpr
      ⟨hf.context_mem_omega, hf.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)⟩,
      by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hf⟩

@[simp] theorem kpair_mem_allClosedInternalFormulas {n p : V} :
    (⟨n, p⟩ₖ : V) ∈ allClosedInternalFormulas V ↔ IsInternalSetFormula (∅ : V) n p := by
  rw [mem_allClosedInternalFormulas]
  constructor
  · rintro ⟨m, q, hEq, hf⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
    exact hf
  · exact fun hf ↦ ⟨n, p, rfl, hf⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem setStructure_rel_mem (a b : V) :
    Structure.rel (L := ℒₛₑₜ) (M := V) Language.Set.Rel.mem ![a, b] ↔ a ∈ b := Iff.rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem zero_mem_succ_of_mem_omega {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  letI := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := n) with hLt | hEq | hGt
  · exact mem_succ_iff.mpr (Or.inr hLt)
  · exact hEq ▸ mem_succ_self (0 : V)
  · rw [zero_def] at hGt
    exact (not_mem_empty hGt).elim

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedOmega_iff (w : V) :
    V ⊧/![w] boundedOmega ↔ w = (ω : V) := by
  have hRaw : V ⊧/![w] boundedOmega ↔
      IsOrdinal w ∧ (∃ z, z ∈ w) ∧ (∀ a ∈ w, ∃ b ∈ w, b = succ a) ∧
        (∀ a ∈ w, a = ∅ ∨ ∃ u ∈ a, a = succ u) := by
    simp [boundedOmega, eval_boundedInsertGraph_iff, eval_boundedZeroOrSuccessorGraph_iff,
      SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨hOrd, ⟨z, hz⟩, hSucc, hNat⟩
    have hLimit : IsLimitOrdinal w := by
      refine ⟨hOrd, fun h0 ↦ not_mem_empty (h0 ▸ hz), ?_⟩
      rintro ⟨γ, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hSucc γ (mem_succ_self γ)
      exact mem_irrefl (succ γ) hb
    apply subset_antisymm
    · intro a ha
      letI := hOrd.of_mem ha
      rcases IsOrdinal.mem_trichotomy (α := a) (β := (ω : V)) with hLt | rfl | hGt
      · exact hLt
      · exfalso
        rcases hNat (ω : V) ha with h0 | ⟨u, hu, hEq⟩
        · exact not_mem_empty (h0 ▸ empty_mem_ω (V := V))
        · exact mem_irrefl (ω : V) (hEq ▸ ω_succ_closed hu)
      · exfalso
        have hωw : (ω : V) ∈ w := hOrd.transitive a ha (ω : V) hGt
        rcases hNat (ω : V) hωw with h0 | ⟨u, hu, hEq⟩
        · exact not_mem_empty (h0 ▸ empty_mem_ω (V := V))
        · exact mem_irrefl (ω : V) (hEq ▸ ω_succ_closed hu)
    · exact hLimit.omega_subset
  · rintro rfl
    refine ⟨IsOrdinal.ω, ⟨0, zero_mem_ω⟩, fun a ha ↦ ⟨succ a, ω_succ_closed ha, rfl⟩, ?_⟩
    intro a ha
    have hNatA := (eval_boundedNaturalGraph_iff (#0 : Semiterm ℒₛₑₜ Empty 1) ![a] Empty.elim).mpr ha
    have hZeroOrSucc : V ⊧/![a] (boundedZeroOrSuccessorGraph #0) := by
      simpa [boundedNaturalGraph] using hNatA |>.2.1
    exact (eval_boundedZeroOrSuccessorGraph_iff (#0 : Semiterm ℒₛₑₜ Empty 1)
      ![a] Empty.elim).mp hZeroOrSucc

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedFinitePowerStep_iff (P X : V) :
    V ⊧/![P, X] boundedFinitePowerStep ↔
      (∀ z ∈ P, z ⊆ X) ∧ (∅ : V) ∈ P ∧ ∀ z ∈ P, ∀ a ∈ X, insert a z ∈ P := by
  have hRaw : V ⊧/![P, X] boundedFinitePowerStep ↔
      (∀ z ∈ P, ∀ y ∈ z, y ∈ X) ∧ (∃ e ∈ P, ∀ y ∈ e, False) ∧
        ∀ z ∈ P, ∀ a ∈ X, ∃ z' ∈ P, z' = insert a z := by
    simp [boundedFinitePowerStep, eval_boundedInsertGraph_iff, setStructure_rel_mem]
  rw [hRaw]
  constructor
  · rintro ⟨hSub, ⟨e, heP, heEmpty⟩, hIns⟩
    have he0 : e = ∅ := isEmpty_iff_eq_empty.mp heEmpty
    exact ⟨hSub, he0 ▸ heP, fun z hz a ha ↦ by
      obtain ⟨z', hz'P, rfl⟩ := hIns z hz a ha; exact hz'P⟩
  · rintro ⟨hSub, hEmpty, hIns⟩
    exact ⟨hSub, ⟨∅, hEmpty, fun _ h ↦ not_mem_empty h⟩,
      fun z hz a ha ↦ ⟨insert a z, hIns z hz a ha, rfl⟩⟩

theorem boundedFinitePowerStep_eq_power_of_finite {P X : V} (hFin : IsFinite X)
    (h : V ⊧/![P, X] boundedFinitePowerStep) : P = ℘ X := by
  obtain ⟨hSub, hEmpty, hIns⟩ := (eval_boundedFinitePowerStep_iff P X).mp h
  apply mem_ext
  intro B
  rw [mem_power_iff]
  refine ⟨hSub B, fun hBX ↦ ?_⟩
  have hBFin : IsFinite B := IsFinite.of_subset hBX hFin
  have hAll : ∀ Z, IsFinite Z → Z ⊆ X → Z ∈ P := by
    intro Z hZ
    refine finiteSet_induction (P := fun Z ↦ Z ⊆ X → Z ∈ P) (by definability) ?_ ?_ hZ
    · intro _; exact hEmpty
    · intro a Z ih hSubAZ
      exact hIns Z (ih (fun x hx ↦ hSubAZ x (mem_insert.mpr (Or.inr hx)))) a
        (hSubAZ a (mem_insert.mpr (Or.inl rfl)))
  exact hAll B hBFin hBX

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_boundedCumulativeFiniteChain_iff (m R c : V) :
    V ⊧/![m, R, c] boundedCumulativeFiniteChain ↔
      m ∈ (ω : V) ∧ c ∈ R ^ m ∧
      (∃ z ∈ m, z = (0 : V) ∧ ∃ e ∈ R, e = (0 : V) ∧ ⟨z, e⟩ₖ ∈ c) ∧
      (∀ k ∈ m, ∀ sk ∈ m, ∀ X ∈ R, ∀ P ∈ R,
        (sk = succ k ∧ ⟨k, X⟩ₖ ∈ c ∧ ⟨sk, P⟩ₖ ∈ c) →
          V ⊧/![P, X] boundedFinitePowerStep) := by
  have hSub (k sk X P : V) :
      (fun i : Fin 2 ↦
        ![P, X, sk, k, m, R, c]
          (closedSetTermIndex ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 7) i))) = ![P, X] := by
    funext i; fin_cases i <;> rfl
  simp [boundedCumulativeFiniteChain, eval_boundedNaturalGraph_iff,
    eval_boundedNumeralGraph_iff, eval_boundedInsertGraph_iff, SetTheory.succ,
    Semiformula.eval_substs, hSub]

theorem boundedCumulativeFiniteChain_sound {m R c : V}
    (h : V ⊧/![m, R, c] boundedCumulativeFiniteChain) :
    m ∈ (ω : V) ∧ c ∈ R ^ m ∧ (0 : V) ∈ m ∧
      ∀ k ∈ m, value c k = cumulativeHierarchy k := by
  obtain ⟨hm, hc, ⟨_, hzM, rfl, _, _, rfl, hZeroRow⟩, hStep⟩ :=
    (eval_boundedCumulativeFiniteChain_iff m R c).mp h
  refine ⟨hm, hc, hzM, ?_⟩
  have hAll : ∀ k ∈ (ω : V), k ∈ m → value c k = cumulativeHierarchy k := by
    apply naturalNumber_induction
      (P := fun k ↦ k ∈ m → value c k = cumulativeHierarchy k) (by definability)
    · intro _
      rw [value_eq_of_kpair_mem hc hZeroRow, cumulativeHierarchy_zero, zero_def]
    · intro k hk ih hskm
      have hkm : k ∈ m := (IsOrdinal.nat hm).transitive (succ k) hskm k (mem_succ_self k)
      have hPrev : value c k = cumulativeHierarchy k := ih hkm
      have hXkR : value c k ∈ R := range_subset_of_mem_function hc _ (value_mem_range hc hkm)
      have hPkR : value c (succ k) ∈ R :=
        range_subset_of_mem_function hc _ (value_mem_range hc hskm)
      have hRowK : ⟨k, value c k⟩ₖ ∈ c := by
        letI := IsFunction.of_mem hc
        exact (IsFunction.value_eq_iff_kpair_mem
          ((domain_eq_of_mem_function hc).symm ▸ hkm)).mp rfl
      have hRowSK : ⟨succ k, value c (succ k)⟩ₖ ∈ c := by
        letI := IsFunction.of_mem hc
        exact (IsFunction.value_eq_iff_kpair_mem
          ((domain_eq_of_mem_function hc).symm ▸ hskm)).mp rfl
      have hStepVal := hStep k hkm (succ k) hskm (value c k) hXkR (value c (succ k)) hPkR
        ⟨rfl, hRowK, hRowSK⟩
      rw [hPrev] at hStepVal
      rw [boundedFinitePowerStep_eq_power_of_finite (isFinite_cumulativeHierarchy_of_mem_omega hk)
        hStepVal, cumulativeHierarchy_succ (IsOrdinal.nat hk)]
  intro k hkm
  exact hAll k (IsOrdinal.ω.transitive m hm k hkm) hkm

theorem cumulativeFiniteChain_satisfies {m : V} (hm : m ∈ (ω : V)) (h0 : (0 : V) ∈ m) :
    V ⊧/![m, range (cumulativeFiniteChain m), cumulativeFiniteChain m]
      boundedCumulativeFiniteChain := by
  let c := cumulativeFiniteChain m
  let R := range c
  have hf : IsFunction c := classFunctionRestriction.isFunction _ _ _
  have hDom : domain c = m := domain_classFunctionRestriction _ _ _
  have hcMem : c ∈ R ^ m := by
    rw [← hDom]
    exact IsFunction.mem_function c
  have hZeroRow : ⟨(0 : V), (0 : V)⟩ₖ ∈ c :=
    kpair_mem_classFunctionRestriction.mpr ⟨h0, by rw [cumulativeHierarchy_zero, zero_def]⟩
  have hZeroR : (0 : V) ∈ R := mem_range_of_kpair_mem hZeroRow
  refine (eval_boundedCumulativeFiniteChain_iff m R c).mpr
    ⟨hm, hcMem, ⟨0, h0, rfl, 0, hZeroR, rfl, hZeroRow⟩, ?_⟩
  rintro k hkm sk _ X _ P _ ⟨rfl, hRowX, hRowP⟩
  have hkω : k ∈ (ω : V) := IsOrdinal.ω.transitive m hm k hkm
  have hX : X = cumulativeHierarchy k := (kpair_mem_classFunctionRestriction.mp hRowX).2
  have hP : P = cumulativeHierarchy (succ k) := (kpair_mem_classFunctionRestriction.mp hRowP).2
  rw [hX, hP, cumulativeHierarchy_succ (IsOrdinal.nat hkω)]
  apply (eval_boundedFinitePowerStep_iff _ _).mpr
  refine ⟨fun z hz ↦ mem_power_iff.mp hz, mem_power_iff.mpr (empty_subset _), ?_⟩
  intro z hz a ha
  apply mem_power_iff.mpr
  intro y hy
  rcases mem_insert.mp hy with rfl | hyz
  · exact ha
  · exact mem_power_iff.mp hz y hyz

theorem cumulativeFiniteChain_mem_vOmega {m : V} (hm : m ∈ (ω : V)) :
    cumulativeFiniteChain m ∈ cumulativeHierarchy (ω : V) ∧
      range (cumulativeFiniteChain m) ∈ cumulativeHierarchy (ω : V) := by
  have hFinM : IsFinite m := IsFinite.of_mem_ω hm
  have hSubR : range (cumulativeFiniteChain m) ⊆ cumulativeHierarchy (ω : V) := by
    intro Y hY
    obtain ⟨k, hk⟩ := mem_range_iff.mp hY
    obtain ⟨hkm, rfl⟩ := kpair_mem_classFunctionRestriction.mp hk
    have hkω := IsOrdinal.ω.transitive m hm k hkm
    exact (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr
      ⟨succ k, ω_succ_closed hkω,
        by rw [cumulativeHierarchy_succ (IsOrdinal.nat hkω)]; exact mem_power_iff.mpr (subset_refl _)⟩
  have hSubC : cumulativeFiniteChain m ⊆ cumulativeHierarchy (ω : V) := by
    intro p hp
    obtain ⟨k, hkm, rfl⟩ := mem_classFunctionRestriction.mp hp
    have hkω := IsOrdinal.ω.transitive m hm k hkm
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hkω)
      (hSubR _ (mem_range_of_kpair_mem (kpair_mem_classFunctionRestriction.mpr ⟨hkm, rfl⟩)))
  letI : IsFunction (cumulativeFiniteChain m) := classFunctionRestriction.isFunction _ _ _
  have hFinC : IsFinite (cumulativeFiniteChain m) :=
    IsFunction.finite_of_finite_domain (by simpa [cumulativeFiniteChain] using hFinM)
  have hFinR : IsFinite (range (cumulativeFiniteChain m)) :=
    (classFunctionRestriction.isFunction _ _ _).range_isFinite
      (by simpa [cumulativeFiniteChain] using hFinM)
  have hClosed := constructibleHierarchy_limit_godelClosed (isLimitOrdinal_omega (V := V))
  have hEmpty : (∅ : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  rw [constructibleHierarchy_omega_eq_cumulativeHierarchy] at hClosed
  exact ⟨hClosed.finite_subset_mem hEmpty hFinC hSubC,
    hClosed.finite_subset_mem hEmpty hFinR hSubR⟩

theorem eval_boundedVOmega_iff (U : V) :
    V ⊧/![(ω : V), U] boundedVOmega ↔ U = cumulativeHierarchy (ω : V) := by
  have hRaw : V ⊧/![(ω : V), U] boundedVOmega ↔
      (∀ x ∈ U, ∃ m ∈ (ω : V), ∃ R ∈ U, ∃ c ∈ U, ∃ n ∈ m, ∃ X ∈ R,
        V ⊧/![m, R, c] boundedCumulativeFiniteChain ∧ ⟨n, X⟩ₖ ∈ c ∧ x ∈ X) ∧
      (∀ n ∈ (ω : V), ∃ m ∈ (ω : V), ∃ R ∈ U, ∃ c ∈ U, ∃ X ∈ R,
        m = succ n ∧ V ⊧/![m, R, c] boundedCumulativeFiniteChain ∧ ⟨n, X⟩ₖ ∈ c ∧ X ⊆ U) := by
    have hSub1 (x m R c n X : V) :
        (fun i : Fin 3 ↦
          ![X, n, c, R, m, x, (ω : V), U]
            (closedSetTermIndex ((![#4, #3, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 8) i))) = ![m, R, c] := by
      funext i; fin_cases i <;> rfl
    have hSub2 (n m R c X : V) :
        (fun i : Fin 3 ↦
          ![X, c, R, m, n, (ω : V), U]
            (closedSetTermIndex ((![#3, #2, #1] : Fin 3 → Semiterm ℒₛₑₜ Empty 7) i))) = ![m, R, c] := by
      funext i; fin_cases i <;> rfl
    simp [boundedVOmega, eval_boundedInsertGraph_iff, setStructure_rel_mem, SetTheory.succ,
      Semiformula.eval_substs, subset_def, hSub1, hSub2]
  rw [hRaw]
  constructor
  · rintro ⟨hSub, hSup⟩
    apply subset_antisymm
    · intro x hx
      obtain ⟨m, hm, R, _, c, _, n, hnm, X, _, hChain, hRow, hxX⟩ := hSub x hx
      obtain ⟨_, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
      have hXEq : X = cumulativeHierarchy n :=
        (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
      exact (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr
        ⟨n, IsOrdinal.ω.transitive m hm n hnm, hXEq ▸ hxX⟩
    · intro x hx
      obtain ⟨n, hn, hxn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
      obtain ⟨m, _, R, _, c, _, X, _, rfl, hChain, hRow, hXU⟩ := hSup n hn
      obtain ⟨_, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
      have hXEq : X = cumulativeHierarchy n :=
        (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n (mem_succ_self n))
      exact hXU x (hXEq.symm ▸ hxn)
  · rintro rfl
    constructor
    · intro x hx
      obtain ⟨n, hn, hxn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
      let m := succ n
      have hm : m ∈ (ω : V) := ω_succ_closed hn
      have h0m : (0 : V) ∈ m := zero_mem_succ_of_mem_omega hn
      obtain ⟨hcHF, hRHF⟩ := cumulativeFiniteChain_mem_vOmega hm
      have hRow : ⟨n, cumulativeHierarchy n⟩ₖ ∈ cumulativeFiniteChain m :=
        kpair_mem_classFunctionRestriction.mpr ⟨mem_succ_self n, rfl⟩
      exact ⟨m, hm, range (cumulativeFiniteChain m), hRHF, cumulativeFiniteChain m, hcHF,
        n, mem_succ_self n, cumulativeHierarchy n, mem_range_of_kpair_mem hRow,
        cumulativeFiniteChain_satisfies hm h0m, hRow, hxn⟩
    · intro n hn
      let m := succ n
      have hm : m ∈ (ω : V) := ω_succ_closed hn
      have h0m : (0 : V) ∈ m := zero_mem_succ_of_mem_omega hn
      obtain ⟨hcHF, hRHF⟩ := cumulativeFiniteChain_mem_vOmega hm
      have hRow : ⟨n, cumulativeHierarchy n⟩ₖ ∈ cumulativeFiniteChain m :=
        kpair_mem_classFunctionRestriction.mpr ⟨mem_succ_self n, rfl⟩
      exact ⟨m, hm, range (cumulativeFiniteChain m), hRHF, cumulativeFiniteChain m, hcHF,
        cumulativeHierarchy n, mem_range_of_kpair_mem hRow, rfl,
        cumulativeFiniteChain_satisfies hm h0m, hRow,
        cumulativeHierarchy_mono (IsOrdinal.nat hn) IsOrdinal.ω (IsOrdinal.ω.transitive n hn)⟩

theorem eval_boundedAllClosedFormulas_iff (F : V) :
    V ⊧/![(ω : V), cumulativeHierarchy (ω : V), F] boundedAllClosedFormulas ↔
      F = allClosedInternalFormulas V := by
  let U := cumulativeHierarchy (ω : V)
  have hTwo (r : V) : (r = (0 : V) ∨ r = (1 : V)) ↔ r ∈ (2 : V) := by
    simp [two_def, one_def, zero_def, mem_insert, mem_singleton_iff]
  have hRaw : V ⊧/![(ω : V), U, F] boundedAllClosedFormulas ↔
      (∃ e ∈ U, e = (0 : V) ∧ IsSupportedInternalSetFormulaCertificate e F U) ∧
      (∀ n ∈ (ω : V), ∀ r ∈ (ω : V), (r = (0 : V) ∨ r = (1 : V)) → ∀ i ∈ n, ∀ j ∈ n,
        ∃ t ∈ U, ∃ u ∈ U, ∃ p ∈ U,
          t = internalSetBvar i ∧ u = internalSetBvar j ∧
          p = internalSetRel r t u ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ r ∈ (ω : V), (r = (0 : V) ∨ r = (1 : V)) → ∀ i ∈ n, ∀ j ∈ n,
        ∃ t ∈ U, ∃ u ∈ U, ∃ p ∈ U,
          t = internalSetBvar i ∧ u = internalSetBvar j ∧
          p = internalSetNRel r t u ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∃ p ∈ U, p = internalSetVerum ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∃ p ∈ U, p = internalSetFalsum ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ a ∈ U, ∀ b ∈ U, ⟨n, a⟩ₖ ∈ F → ⟨n, b⟩ₖ ∈ F →
        ∃ p ∈ U, p = internalSetAnd a b ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ a ∈ U, ∀ b ∈ U, ⟨n, a⟩ₖ ∈ F → ⟨n, b⟩ₖ ∈ F →
        ∃ p ∈ U, p = internalSetOr a b ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ a ∈ U, (sn = succ n ∧ ⟨sn, a⟩ₖ ∈ F) →
        ∃ p ∈ U, p = internalSetAll a ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ a ∈ U, (sn = succ n ∧ ⟨sn, a⟩ₖ ∈ F) →
        ∃ p ∈ U, p = internalSetExs a ∧ ⟨n, p⟩ₖ ∈ F) := by
    simp [boundedAllClosedFormulas, boundedAllClosedFormulasAtomClosed,
      boundedAllClosedFormulasBinaryClosed, boundedAllClosedFormulasUnaryClosed,
      eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff,
      eval_boundedInternalSetAtomGraph_iff, eval_boundedInternalSetBinaryGraph_iff,
      eval_boundedInternalSetVerumGraph_iff, eval_boundedInternalSetFalsumGraph_iff,
      eval_boundedInsertGraph_iff, Semiformula.eval_substs, closedSetTermIndex,
      SetTheory.succ, internalSetBvar, internalSetRel, internalSetNRel,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs, U]
  rw [hRaw]
  constructor
  · rintro ⟨⟨e, _, rfl, hCert⟩, hRel, hNRel, hVer, hFal, hAnd, hOr, hAll, hExs⟩
    rw [zero_def] at hCert
    apply subset_antisymm
    · intro z hz
      obtain ⟨n, _, p, _, rfl, _⟩ := hCert z hz
      exact kpair_mem_allClosedInternalFormulas.mpr (hCert.forget.formula hz)
    · intro z hz
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hz
      refine hp.induction (fun n p ↦ (⟨n, p⟩ₖ : V) ∈ F) (by definability)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro n r t u hn hr ht hu
        rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨_, h, _⟩
        · rcases hu.2 with ⟨j, hj, rfl⟩ | ⟨_, h, _⟩
          · have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive 2 (ofNat_mem_ω 2) r hr
            obtain ⟨_, _, _, _, _, _, htEq, huEq, hpEq, hMem⟩ :=
              hRel n hn r hrω ((hTwo r).mpr hr) i hi j hj
            rw [htEq, huEq] at hpEq
            exact hpEq ▸ hMem
          · exact (not_mem_empty h).elim
        · exact (not_mem_empty h).elim
      · intro n r t u hn hr ht hu
        rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨_, h, _⟩
        · rcases hu.2 with ⟨j, hj, rfl⟩ | ⟨_, h, _⟩
          · have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive 2 (ofNat_mem_ω 2) r hr
            obtain ⟨_, _, _, _, _, _, htEq, huEq, hpEq, hMem⟩ :=
              hNRel n hn r hrω ((hTwo r).mpr hr) i hi j hj
            rw [htEq, huEq] at hpEq
            exact hpEq ▸ hMem
          · exact (not_mem_empty h).elim
        · exact (not_mem_empty h).elim
      · intro n hn
        obtain ⟨_, _, hpEq, hMem⟩ := hVer n hn
        exact hpEq ▸ hMem
      · intro n hn
        obtain ⟨_, _, hpEq, hMem⟩ := hFal n hn
        exact hpEq ▸ hMem
      · intro n a b ha hb iha ihb
        obtain ⟨_, _, hpEq, hMem⟩ := hAnd n ha.context_mem_omega
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
          b (hb.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) iha ihb
        exact hpEq ▸ hMem
      · intro n a b ha hb iha ihb
        obtain ⟨_, _, hpEq, hMem⟩ := hOr n ha.context_mem_omega
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
          b (hb.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) iha ihb
        exact hpEq ▸ hMem
      · intro n a hn ha iha
        obtain ⟨_, _, hpEq, hMem⟩ := hAll n hn (succ n) (ω_succ_closed hn)
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) ⟨rfl, iha⟩
        exact hpEq ▸ hMem
      · intro n a hn ha iha
        obtain ⟨_, _, hpEq, hMem⟩ := hExs n hn (succ n) (ω_succ_closed hn)
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) ⟨rfl, iha⟩
        exact hpEq ▸ hMem
  · rintro rfl
    have hCert : IsSupportedInternalSetFormulaCertificate (∅ : V) (allClosedInternalFormulas V) U := by
      intro z hz
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hz
      have hnU : n ∈ U := mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega
      have hpU : p ∈ U := hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)
      refine ⟨n, hnU, p, hpU, rfl, hp.context_mem_omega, ?_⟩
      obtain ⟨C, hCHF, U', hU'HF, hWit⟩ := hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
      obtain ⟨hSC, hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWit
      have hU'Sub : U' ⊆ U := isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive U' hU'HF
      have hCSub : C ⊆ allClosedInternalFormulas V := fun w hw ↦ by
        obtain ⟨m, _, q, _, rfl, _⟩ := hSC w hw
        exact kpair_mem_allClosedInternalFormulas.mpr (hSC.forget.formula hw)
      obtain ⟨m, _, q, _, hEq, hClause⟩ := hSC _ hRoot
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      exact (hClause.mono hCSub hU'Sub).2
    refine ⟨⟨0, by simpa [zero_def] using isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        rfl, by simpa [zero_def] using hCert⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn r _ hr i hi j hj
      have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩
      have hu : IsInternalSetTerm (∅ : V) n (internalSetBvar j) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hj⟩
      have hp : IsInternalSetFormula (∅ : V) n
          (internalSetRel r (internalSetBvar i) (internalSetBvar j)) :=
        isInternalSetFormula_rel_iff.mpr ⟨hn, (hTwo r).mp hr, ht, hu⟩
      exact ⟨internalSetBvar i,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn i hi)),
        internalSetBvar j,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn j hj)),
        internalSetRel r (internalSetBvar i) (internalSetBvar j),
        hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, rfl, rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n hn r _ hr i hi j hj
      have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩
      have hu : IsInternalSetTerm (∅ : V) n (internalSetBvar j) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hj⟩
      have hp : IsInternalSetFormula (∅ : V) n
          (internalSetNRel r (internalSetBvar i) (internalSetBvar j)) :=
        isInternalSetFormula_nrel_iff.mpr ⟨hn, (hTwo r).mp hr, ht, hu⟩
      exact ⟨internalSetBvar i,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn i hi)),
        internalSetBvar j,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn j hj)),
        internalSetNRel r (internalSetBvar i) (internalSetBvar j),
        hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, rfl, rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n hn
      have hp : IsInternalSetFormula (∅ : V) n internalSetVerum :=
        isInternalSetFormula_verum_iff.mpr hn
      exact ⟨internalSetVerum, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n hn
      have hp : IsInternalSetFormula (∅ : V) n internalSetFalsum :=
        isInternalSetFormula_falsum_iff.mpr hn
      exact ⟨internalSetFalsum, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n _ a _ b _ ha hb
      have hp := isInternalSetFormula_and_iff.mpr
        ⟨kpair_mem_allClosedInternalFormulas.mp ha, kpair_mem_allClosedInternalFormulas.mp hb⟩
      exact ⟨internalSetAnd a b, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n _ a _ b _ ha hb
      have hp := isInternalSetFormula_or_iff.mpr
        ⟨kpair_mem_allClosedInternalFormulas.mp ha, kpair_mem_allClosedInternalFormulas.mp hb⟩
      exact ⟨internalSetOr a b, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · rintro n hn sn _ a _ ⟨rfl, ha⟩
      have hp := isInternalSetFormula_all_iff.mpr ⟨hn, kpair_mem_allClosedInternalFormulas.mp ha⟩
      exact ⟨internalSetAll a, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · rintro n hn sn _ a _ ⟨rfl, ha⟩
      have hp := isInternalSetFormula_exs_iff.mpr ⟨hn, kpair_mem_allClosedInternalFormulas.mp ha⟩
      exact ⟨internalSetExs a, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedFullAssignments_iff (N T : V) :
    V ⊧/![(ω : V), N, T] boundedFullAssignments ↔ T = internalFiniteAssignments N := by
  have hRaw : V ⊧/![(ω : V), N, T] boundedFullAssignments ↔
      (∀ v ∈ T, ∃ n ∈ (ω : V), v ∈ N ^ n) ∧
      (∃ e ∈ T, ∀ y ∈ e, False) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ v ∈ T,
        (sn = succ n ∧ v ∈ N ^ n) →
          ∀ x ∈ N, ∃ w' ∈ T, sn = succ n ∧ w' = assignmentPrepend N n x v) := by
    simp [boundedFullAssignments, eval_boundedInsertGraph_iff, SetTheory.succ,
      Semiformula.eval_substs, closedSetTermIndex]
  rw [hRaw]
  constructor
  · rintro ⟨hSub, ⟨e, heT, heEmpty⟩, hStep⟩
    have hEmptyT : (∅ : V) ∈ T := isEmpty_iff_eq_empty.mp heEmpty ▸ heT
    apply subset_antisymm
    · intro v hv
      obtain ⟨n, hn, hvn⟩ := hSub v hv
      exact (mem_internalFiniteAssignments_iff_exists).mpr ⟨n, hn, hvn⟩
    · intro v hv
      obtain ⟨n, hn, hvn⟩ := mem_internalFiniteAssignments_iff_exists.mp hv
      have hAll : ∀ n ∈ (ω : V), ∀ v, v ∈ N ^ n → v ∈ T := by
        apply naturalNumber_induction (P := fun n ↦ ∀ v, v ∈ N ^ n → v ∈ T) (by definability)
        · intro v hv0
          have hvEmpty : v = ∅ := by
            apply mem_ext; intro p
            refine ⟨fun hp ↦ ?_, fun hp ↦ (not_mem_empty hp).elim⟩
            obtain ⟨a, ha0, _, _, _⟩ := mem_prod_iff.mp ((mem_function_iff.mp hv0).1 p hp)
            rw [zero_def] at ha0
            exact (not_mem_empty ha0).elim
          exact hvEmpty ▸ hEmptyT
        · intro k hk ih w hw
          have h0k : (0 : V) ∈ succ k := zero_mem_succ_of_mem_omega hk
          have hxN : value w (0 : V) ∈ N :=
            range_subset_of_mem_function hw _ (value_mem_range hw h0k)
          obtain ⟨v, hvMem, hGraph⟩ := graph_exists_mem_function_of_definableFunction k N
            (fun j ↦ value w (succ j)) (by definability) (by
              intro j hj
              have hjω := IsOrdinal.ω.transitive k hk j hj
              letI := IsOrdinal.nat (ω_succ_closed hjω)
              letI := IsOrdinal.nat hk
              have hsj : succ j ∈ succ k := by
                rcases IsOrdinal.mem_trichotomy (α := succ j) (β := k) with hLt | hEq | hGt
                · exact mem_succ_iff.mpr (Or.inr hLt)
                · exact mem_succ_iff.mpr (Or.inl hEq)
                · exfalso
                  rcases mem_succ_iff.mp hGt with hEq | hkj
                  · exact mem_irrefl j (hEq ▸ hj)
                  · exact mem_irrefl k ((IsOrdinal.nat hk).transitive j hj k hkj)
              exact range_subset_of_mem_function hw _ (value_mem_range hw hsj))
          have hvT : v ∈ T := ih v hvMem
          obtain ⟨w', hw'T, _, rfl⟩ := hStep k hk (succ k) (ω_succ_closed hk) v hvT
            ⟨rfl, hvMem⟩ (value w (0 : V)) hxN
          have hEq : w = assignmentPrepend N k (value w (0 : V)) v := by
            have hvAss : IsInternalAssignment N k v := ⟨hk, hvMem⟩
            have hP := (hvAss.prepend hxN).2
            apply function_ext hw hP
            intro i hi y _ hiy
            have hValEq : value w i = value (assignmentPrepend N k (value w (0 : V)) v) i := by
              rcases internalAssignmentIndex_cases hk hi with rfl | ⟨j, hj, rfl⟩
              · exact (assignmentPrepend_zero hvAss hxN).symm
              · rw [assignmentPrepend_succ hvAss hxN hj]
                exact (value_eq_of_kpair_mem hvMem ((hGraph j hj _).mpr rfl)).symm
            letI := IsFunction.of_mem hP
            apply (IsFunction.value_eq_iff_kpair_mem
              ((domain_eq_of_mem_function hP).symm ▸ hi)).mp
            exact hValEq.symm.trans (value_eq_of_kpair_mem hw hiy)
          exact hEq ▸ hw'T
      exact hAll n hn v hvn
  · rintro rfl
    refine ⟨fun v hv ↦ mem_internalFiniteAssignments_iff_exists.mp hv,
      ⟨∅, (IsInternalAssignment.empty N).mem_internalFiniteAssignments,
        fun _ h ↦ not_mem_empty h⟩, ?_⟩
    rintro n hn sn _ v _ ⟨rfl, hvn⟩ x hx
    exact ⟨assignmentPrepend N n x v,
      (IsInternalAssignment.prepend (show IsInternalAssignment N n v from ⟨hn, hvn⟩) hx).mem_internalFiniteAssignments,
      rfl, rfl⟩

theorem eval_boundedDefFromTruthFamily_iff {M N W H D : V}
    (hMN : M ⊆ N)
    (hH : H = nativeAssignmentTruthFamily N (allClosedInternalFormulas V))
    (hW : W = range H) :
    V ⊧/![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
        M, N, internalFiniteAssignments N, W, H, D] boundedDefFromTruthFamily ↔
      ∀ B : V, B ∈ D ↔ B ∈ definablePowerSet N ∧ B ⊆ M := by
  let U := cumulativeHierarchy (ω : V)
  let F := allClosedInternalFormulas V
  let T := internalFiniteAssignments N
  have hLookup (sn p S : V) :
      NativeAssignmentTruthLookup H F sn p S ↔
        IsInternalSetFormula (∅ : V) sn p ∧ S = nativeAssignmentTruthSlice N sn p := by
    simp only [NativeAssignmentTruthLookup, hH, kpair_mem_nativeAssignmentTruthFamily,
      kpair_mem_allClosedInternalFormulas, kpair.π₁_kpair, kpair.π₂_kpair, and_self_left, F]
  have hMatch (n p v S B : V) (hn : n ∈ (ω : V)) (hv : v ∈ N ^ n)
      (hS : S = nativeAssignmentTruthSlice N (succ n) p) :
      V ⊧/![N, n, succ n, v, S, B] boundedSliceMatchesSet ↔
        ∀ x ∈ N, x ∈ B ↔ InternalSetEval N ∅ ∅ (assignmentPrepend N n x v) p := by
    simp only [boundedSliceMatchesSet, eval_membershipBall, LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.iff_eq, eval_membershipBex, Semiformula.eval_substs,
      eval_boundedAssignmentPrependWitness_iff, Semiformula.eval_rel₂, setStructure_rel_mem,
      Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply forall₂_congr
    intro x hx
    change (x ∈ B ↔ ∃ w' ∈ S, (succ n = succ n ∧ w' = assignmentPrepend N n x v)) ↔ _
    rw [hS]
    constructor
    · intro h
      refine h.trans ⟨?_, ?_⟩
      · rintro ⟨_, hw'S, _, rfl⟩
        exact (mem_nativeAssignmentTruthSlice.mp hw'S).2
      · intro hEval
        exact ⟨assignmentPrepend N n x v,
          mem_nativeAssignmentTruthSlice.mpr
            ⟨(show IsInternalAssignment N n v from ⟨hn, hv⟩).prepend hx, hEval⟩, rfl, rfl⟩
    · intro h
      refine h.trans ⟨?_, ?_⟩
      · intro hEval
        exact ⟨assignmentPrepend N n x v,
          mem_nativeAssignmentTruthSlice.mpr
            ⟨(show IsInternalAssignment N n v from ⟨hn, hv⟩).prepend hx, hEval⟩, rfl, rfl⟩
      · rintro ⟨_, hw'S, _, rfl⟩
        exact (mem_nativeAssignmentTruthSlice.mp hw'S).2
  have hSubC (n p v S : V) (hn : n ∈ (ω : V)) (hv : v ∈ N ^ n)
      (hS : S = nativeAssignmentTruthSlice N (succ n) p) :
      V ⊧/![N, n, succ n, v, S, M] boundedSliceSubsetCarrier ↔
        ∀ x ∈ N, InternalSetEval N ∅ ∅ (assignmentPrepend N n x v) p → x ∈ M := by
    simp only [boundedSliceSubsetCarrier, eval_membershipBall, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, eval_membershipBex, Semiformula.eval_substs,
      eval_boundedAssignmentPrependWitness_iff, Semiformula.eval_rel₂, setStructure_rel_mem,
      Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply forall₂_congr
    intro x hx
    change ((∃ w' ∈ S, (succ n = succ n ∧ w' = assignmentPrepend N n x v)) → x ∈ M) ↔ _
    rw [hS]
    constructor
    · intro h hEval
      exact h ⟨assignmentPrepend N n x v,
        mem_nativeAssignmentTruthSlice.mpr
          ⟨(show IsInternalAssignment N n v from ⟨hn, hv⟩).prepend hx, hEval⟩, rfl, rfl⟩
    · rintro h ⟨_, hw'S, _, rfl⟩
      exact h (mem_nativeAssignmentTruthSlice.mp hw'S).2
  have hRaw : V ⊧/![(ω : V), U, F, M, N, T, W, H, D] boundedDefFromTruthFamily ↔
      (∀ B ∈ D, B ⊆ M ∧ ∃ n ∈ (ω : V), ∃ sn ∈ (ω : V), ∃ p ∈ U, ∃ S ∈ W, ∃ v ∈ T,
        sn = succ n ∧ NativeAssignmentTruthLookup H F sn p S ∧ v ∈ N ^ n ∧
        V ⊧/![N, n, sn, v, S, B] boundedSliceMatchesSet) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ p ∈ U, ∀ S ∈ W, ∀ v ∈ T,
        (sn = succ n ∧ NativeAssignmentTruthLookup H F sn p S ∧ v ∈ N ^ n ∧
          V ⊧/![N, n, sn, v, S, M] boundedSliceSubsetCarrier) →
        ∃ B ∈ D, V ⊧/![N, n, sn, v, S, B] boundedSliceMatchesSet) := by
    have hSubM1 (B n sn p S v : V) :
        (fun i : Fin 6 ↦
          ![v, S, p, sn, n, B, (ω : V), U, F, M, N, T, W, H, D]
            (closedSetTermIndex ((![#10, #4, #3, #0, #1, #5] : Fin 6 → Semiterm ℒₛₑₜ Empty 15) i))) =
              ![N, n, sn, v, S, B] := by
      funext i; fin_cases i <;> rfl
    have hSubSC (n sn p S v : V) :
        (fun i : Fin 6 ↦
          ![v, S, p, sn, n, (ω : V), U, F, M, N, T, W, H, D]
            (closedSetTermIndex ((![#9, #4, #3, #0, #1, #8] : Fin 6 → Semiterm ℒₛₑₜ Empty 14) i))) =
              ![N, n, sn, v, S, M] := by
      funext i; fin_cases i <;> rfl
    have hSubM2 (n sn p S v B : V) :
        (fun i : Fin 6 ↦
          ![B, v, S, p, sn, n, (ω : V), U, F, M, N, T, W, H, D]
            (closedSetTermIndex ((![#10, #5, #4, #1, #2, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 15) i))) =
              ![N, n, sn, v, S, B] := by
      funext i; fin_cases i <;> rfl
    have hIdx : ∀ {k : ℕ} (i : Fin k), closedSetTermIndex (#i : Semiterm ℒₛₑₜ Empty k) = i :=
      fun _ ↦ rfl
    simp [boundedDefFromTruthFamily, eval_boundedInsertGraph_iff, setStructure_rel_mem,
      Semiformula.eval_substs, hSubM1, hSubSC, hSubM2, hIdx, SetTheory.succ, subset_def]
  rw [hRaw]
  constructor
  · rintro ⟨hFwd, hBwd⟩ B
    constructor
    · intro hBD
      obtain ⟨hBM, n, hn, _, _, p, _, S, _, v, _, rfl, hLk, hvn, hMat⟩ := hFwd B hBD
      obtain ⟨hp, hSEq⟩ := (hLookup (succ n) p S).mp hLk
      refine ⟨mem_definablePowerSet_of_native (subset_trans hBM hMN) hp ⟨hn, hvn⟩ ?_, hBM⟩
      exact (hMatch n p v S B hn hvn hSEq).mp hMat
    · rintro ⟨hBDef, hBM⟩
      obtain ⟨_, n, p, v, hp, hv, hDef⟩ := mem_definablePowerSet_iff.mp hBDef
      let S := nativeAssignmentTruthSlice N (succ n) p
      have hLk : NativeAssignmentTruthLookup H F (succ n) p S :=
        (hLookup (succ n) p S).mpr ⟨hp, rfl⟩
      have hSW : S ∈ W := hW ▸ mem_range_of_kpair_mem hLk.2
      have hSubCarry : V ⊧/![N, n, succ n, v, S, M] boundedSliceSubsetCarrier :=
        (hSubC n p v S hv.1 hv.2 rfl).mpr fun x hx hEval ↦ hBM x ((hDef x hx).mpr hEval)
      obtain ⟨B', hB'D, hB'Mat⟩ := hBwd n hv.1 (succ n) (ω_succ_closed hv.1)
        p (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
        S hSW v hv.mem_internalFiniteAssignments ⟨rfl, hLk, hv.2, hSubCarry⟩
      have hB'M : B' ⊆ M := (hFwd B' hB'D).1
      have hB'Def := (hMatch n p v S B' hv.1 hv.2 rfl).mp hB'Mat
      have hEq : B' = B := by
        apply mem_ext; intro x
        constructor
        · intro hxB'
          have hxN := hMN x (hB'M x hxB')
          exact (hDef x hxN).mpr ((hB'Def x hxN).mp hxB')
        · intro hxB
          have hxN := hMN x (hBM x hxB)
          exact (hB'Def x hxN).mpr ((hDef x hxN).mp hxB)
      exact hEq ▸ hB'D
  · intro hD
    constructor
    · intro B hBD
      obtain ⟨hBDef, hBM⟩ := (hD B).mp hBD
      obtain ⟨_, n, p, v, hp, hv, hDef⟩ := mem_definablePowerSet_iff.mp hBDef
      let S := nativeAssignmentTruthSlice N (succ n) p
      have hLk : NativeAssignmentTruthLookup H F (succ n) p S :=
        (hLookup (succ n) p S).mpr ⟨hp, rfl⟩
      refine ⟨hBM, n, hv.1, succ n, ω_succ_closed hv.1,
        p, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        S, hW ▸ mem_range_of_kpair_mem hLk.2, v, hv.mem_internalFiniteAssignments,
        rfl, hLk, hv.2, (hMatch n p v S B hv.1 hv.2 rfl).mpr hDef⟩
    · rintro n hn _ _ p _ S _ v _ ⟨rfl, hLk, hvn, hSubCarry⟩
      obtain ⟨hp, hSEq⟩ := (hLookup (succ n) p S).mp hLk
      have hSubM := (hSubC n p v S hn hvn hSEq).mp hSubCarry
      let B := sep N (fun x ↦ InternalSetEval N ∅ ∅ (assignmentPrepend N n x v) p) (by
        exact Language.DefinableRel₅.comp (P := InternalSetEval)
          (Language.DefinableFunction.const N)
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction₄.comp (F := assignmentPrepend)
            (Language.DefinableFunction.const N)
            (Language.DefinableFunction.const n)
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.const v))
          (Language.DefinableFunction.const p))
      have hBN : B ⊆ N := sep_subset
      have hBM : B ⊆ M := fun x hx ↦ hSubM x (mem_sep_iff.mp hx).1 (mem_sep_iff.mp hx).2
      have hBDef : B ∈ definablePowerSet N :=
        mem_definablePowerSet_of_native hBN hp ⟨hn, hvn⟩ (fun x hx ↦ by
          simp only [B, mem_sep_iff, hx, true_and])
      refine ⟨B, (hD B).mpr ⟨hBDef, hBM⟩, (hMatch n p v S B hn hvn hSEq).mpr fun x hx ↦ ?_⟩
      simp only [B, mem_sep_iff, hx, true_and]

end Semantics

end LO.FirstOrder.SetTheory
