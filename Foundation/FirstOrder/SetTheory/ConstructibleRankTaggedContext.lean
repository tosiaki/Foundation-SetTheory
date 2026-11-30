module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedTarskiReplay
public import Foundation.FirstOrder.SetTheory.InternalSetTaitQuantifierCongruence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

/-- Closing a matrix and then interpreting it is literally native closure
of the interpreted matrix. The assigned predicates may be nonstandard. -/
theorem value_semisentence_allClosure {n : ℕ} (φ : Semisentence L n) :
    I.value ((∀⁰* φ : Sentence L) : SyntacticFormula L) =
      internalSetAllClosure (I.value (φ : SyntacticSemiformula L n)) (n : V) := by
  induction n with
  | zero => exact (internalSetAllClosure_zero _).symm
  | succ n ih =>
    rw [allClosure_succ,ih,num_succ_def,internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    apply congrArg (fun x ↦ internalSetAllClosure x (n : V))
    change I.value (Rew.emb ▹ (∀⁰ φ)) = _
    rw [Rewriting.app_all,Rew.q_emb]
    rfl

/-- The actual native substitution of a tuple of open terms into an
interpreted external matrix. Its free labels need not be external numerals. -/
noncomputable def ruleInstance {n : ℕ} (b : V) (φ : Semisentence L n) : V :=
  internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (I.value (φ : SyntacticSemiformula L n))

theorem ruleInstance_open {n : ℕ} {b : V} (φ : Semisentence L n)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    IsInternalSetOpenFormula (I.ruleInstance b φ) :=
  (I.value_formula _).subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function

theorem ruleInstance_imp {n : ℕ} (b : V) (φ ψ : Semisentence L n) :
    I.ruleInstance b (φ ➝ ψ) = internalSetImp (I.ruleInstance b φ) (I.ruleInstance b ψ) := by
  have h : I.value ((φ ➝ ψ : Semisentence L n) : SyntacticSemiformula L n) =
      internalSetImp (I.value (φ : SyntacticSemiformula L n)) (I.value (ψ : SyntacticSemiformula L n)) := by
    change I.value (Rew.emb ▹ (∼φ ⋎ ψ)) = _
    simp only [LogicalConnective.HomClass.map_or,LogicalConnective.HomClass.map_neg]
    exact congrArg₂ internalSetOr (I.value_neg _) rfl
  unfold ruleInstance
  rw [h]
  change internalSetSubstAt _ _ _ _ (0 : V) (internalSetOr (internalSetNeg _) _) = _
  rw [internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_neg (I.value_formula _) zero_mem_ω]
  rfl

theorem ruleInstance_and {n : ℕ} (b : V) (φ ψ : Semisentence L n) :
    I.ruleInstance b (φ ⋏ ψ) = internalSetAnd (I.ruleInstance b φ) (I.ruleInstance b ψ) :=
  internalSetSubstAt_and zero_mem_ω

/-- Apply a proved universally closed schematic matrix, preserving its
entire side context and accepting any native tuple of open terms. -/
theorem apply_ruleInstance {T Γ b : V} {n : ℕ} (φ : Semisentence L n)
    (h : InternalSetTaitProvable T (insert (I.value ((∀⁰* φ : Sentence L) : SyntacticFormula L)) Γ))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    InternalSetTaitProvable T (insert (I.ruleInstance b φ) Γ) := by
  rw [I.value_semisentence_allClosure φ] at h
  exact h.allClosure_elim_terms (I.value_formula _) hb

end NativeSetRelationAssignment

/-- Two actual signed Tait derivations in a common one-sided context.
This is the input layout of the existing native congruence rules. -/
structure InternalSetSignedEquivalenceIn (T Γ p q : V) : Prop where
  forward : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ))
  backward : InternalSetTaitProvable T (insert (internalSetNeg q) (insert p Γ))

namespace InternalSetSignedEquivalenceIn
variable {T Γ p q r s : V}

theorem symm (h : InternalSetSignedEquivalenceIn T Γ p q) : InternalSetSignedEquivalenceIn T Γ q p :=
  ⟨h.backward,h.forward⟩

private theorem signed_cut
    (left : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)))
    (right : InternalSetTaitProvable T (insert (internalSetNeg q) (insert r Γ))) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert r Γ)) := by
  have hΓ : IsInternalSetSequent Γ := left.sequent.subset (by intro x hx; simp [hx])
  have hp := left.sequent.2 (internalSetNeg p) (by simp)
  have hq := left.sequent.2 q (by simp)
  have hr := right.sequent.2 r (by simp)
  let Δ := insert (internalSetNeg p) (insert r Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hr).insert hp
  have h₁ : InternalSetTaitProvable T (insert q Δ) := left.weaken (hΔ.insert hq) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp [Δ]
    · rcases mem_insert.mp hx with rfl | hx
      · simp
      · simp [Δ,hx])
  have h₂ : InternalSetTaitProvable T (insert (internalSetNeg q) Δ) := right.weaken (hΔ.insert hq.neg) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · rcases mem_insert.mp hx with rfl | hx
      · simp [Δ]
      · simp [Δ,hx])
  exact h₁.cut h₂ hΔ hq

theorem trans (h : InternalSetSignedEquivalenceIn T Γ p q) (h' : InternalSetSignedEquivalenceIn T Γ q r) :
    InternalSetSignedEquivalenceIn T Γ p r := ⟨signed_cut h.forward h'.forward,signed_cut h'.backward h.backward⟩

theorem conj (h : InternalSetSignedEquivalenceIn T Γ p q) (h' : InternalSetSignedEquivalenceIn T Γ r s) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAnd p r) (internalSetAnd q s) :=
  ⟨h.forward.and_congr_context h'.forward,h.backward.and_congr_context h'.backward⟩

theorem disj (h : InternalSetSignedEquivalenceIn T Γ p q) (h' : InternalSetSignedEquivalenceIn T Γ r s) :
    InternalSetSignedEquivalenceIn T Γ (internalSetOr p r) (internalSetOr q s) :=
  ⟨h.forward.or_congr_context h'.forward,h.backward.or_congr_context h'.backward⟩

theorem neg (h : InternalSetSignedEquivalenceIn T Γ p q) :
    InternalSetSignedEquivalenceIn T Γ (internalSetNeg p) (internalSetNeg q) := by
  have hp := h.backward.sequent.2 p (by simp)
  have hq := h.forward.sequent.2 q (by simp)
  have swap (a b : V) : insert a (insert b Γ) = insert b (insert a Γ) := by ext x; simp [or_left_comm]
  constructor
  · rw [internalSetNeg_neg hp,swap]
    exact h.backward
  · rw [internalSetNeg_neg hq,swap]
    exact h.forward

end InternalSetSignedEquivalenceIn

namespace SetSatisfactionNode

/-- GOOD and the constructor guard are needed only as contextual proofs;
neither is required to be a theorem on its own. This gives native
derivations of *both* implications in Γ, on the supplied open terms. -/
theorem rankTagged_context_implications (k : SetSatisfactionNode) {R Γ b : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood R) Γ))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedGuard) Γ)) :
    let I := nativeSetPredicateExpansion hR
    let S := I.ruleInstance b rankTaggedSource
    let D := I.ruleInstance b k.rankTaggedReduct
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetImp S D) Γ) ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetImp D S) Γ) := by
  let I := nativeSetPredicateExpansion hR
  have hΓ : IsInternalSetSequent Γ := good.sequent.subset (by intro x hx; simp [hx])
  have h := k.nativeZFProvable_rankTaggedClause_imp hR
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  have hRule := hc.modusPonens_context good
  rw [schematicPredicateStep_eq _ hR] at hRule
  let φ := k.rankTaggedGuard ➝ ((rankTaggedSource ➝ k.rankTaggedReduct) ⋏ (k.rankTaggedReduct ➝ rankTaggedSource))
  have hMat := I.apply_ruleInstance φ hRule hb
  dsimp only [φ] at hMat
  rw [I.ruleInstance_imp,I.ruleInstance_and,I.ruleInstance_imp,I.ruleInstance_imp] at hMat
  have heq := hMat.modusPonens_context hg
  exact ⟨heq.and_elim_left_context,heq.and_elim_right_context⟩

/-- The guarded node is interchangeable with its actual Tarski reduct
under the same side assumptions, even in signed constructor transports. -/
theorem rankTagged_signed_equiv (k : SetSatisfactionNode) {R Γ b : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood R) Γ))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedGuard) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hR).ruleInstance b rankTaggedSource)
      ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedReduct) := by
  have h := k.rankTagged_context_implications hR hb good hg
  exact ⟨h.1.imp_expand_context ((nativeSetPredicateExpansion hR).ruleInstance_open _ hb),
    h.2.imp_expand_context ((nativeSetPredicateExpansion hR).ruleInstance_open _ hb)⟩

end SetSatisfactionNode
end LO.FirstOrder.SetTheory
