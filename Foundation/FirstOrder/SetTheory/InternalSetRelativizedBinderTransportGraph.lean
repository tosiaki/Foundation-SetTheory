module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContextQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetEqualityEnvironment
public import Foundation.FirstOrder.SetTheory.InternalSetBinderAssignmentReplay

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace InternalSetSignedEquivalenceIn

/-- Eliminate an auxiliary witness from a signed comparison. Totality
is needed only for the reverse implication; uniqueness is not needed.
The induction hypothesis assumes g at the actual fresh witness, while
the target q contains no such variable and is therefore shifted. -/
theorem exs_total_graph {T Γ g p q : V}
    (hg : IsInternalSetFormula (ω : V) (1 : V) g) (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetOpenFormula q)
    (total : InternalSetTaitProvable T (insert (internalSetExs g) Γ))
    (ih : InternalSetSignedEquivalenceIn T (insert (internalSetNeg (internalSetSyntacticFree g)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn T Γ (internalSetExs (internalSetAnd g p)) q := by
  have hΓ : IsInternalSetSequent Γ := total.sequent.subset (by intro x hx; simp [hx])
  have hgp : IsInternalSetFormula (ω : V) (1 : V) (internalSetAnd g p) := isInternalSetFormula_and_iff.mpr ⟨hg,hp⟩
  have hFree : internalSetSyntacticFree (internalSetAnd g p) =
      internalSetAnd (internalSetSyntacticFree g) (internalSetSyntacticFree p) := internalSetSubstAt_and zero_mem_ω
  have hE : IsInternalSetOpenFormula (internalSetExs (internalSetAnd g p)) := isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω,hgp⟩
  have hEg : IsInternalSetOpenFormula (internalSetExs g) := isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω,hg⟩
  have perm (x y z Δ : V) : insert x (insert y (insert z Δ)) = insert z (insert x (insert y Δ)) := by
    ext w; simp [or_left_comm]
  constructor
  · rw [internalSetNeg_exs]
    apply InternalSetTaitProvable.all_intro_context hgp.neg (hΓ.insert hq)
    rw [internalSetSyntacticFree_neg hgp,hFree,internalSetNeg_and,internalSetShiftSequent_insert]
    apply InternalSetTaitProvable.or_pack_context
    rw [← perm]
    exact ih.forward
  · let Δ := insert (internalSetNeg q) Γ
    have hΔ : IsInternalSetSequent Δ := hΓ.insert hq.neg
    let D := insert (internalSetNeg (internalSetSyntacticFree g)) (internalSetShiftSequent Δ)
    have hD : IsInternalSetSequent D := hΔ.shift.insert hg.syntacticFree.neg
    have gCase : InternalSetTaitProvable T (insert (internalSetSyntacticFree g) D) :=
      internalSetTaitProvable_closed (p := internalSetSyntacticFree g) (hD.insert hg.syntacticFree)
        (by simp) (by simp [D])
    have pCase : InternalSetTaitProvable T (insert (internalSetSyntacticFree p) D) := by
      have he : insert (internalSetSyntacticFree p) D =
          insert (internalSetNeg (internalSetSyntacticShift q))
            (insert (internalSetSyntacticFree p) (insert (internalSetNeg (internalSetSyntacticFree g)) (internalSetShiftSequent Γ))) := by
        dsimp only [D,Δ]
        rw [internalSetShiftSequent_insert,internalSetSyntacticShift_neg hq]
        exact perm .. 
      exact he.symm ▸ ih.backward
    have gpCase := gCase.and_intro_context pCase
    have swap (x y Z : V) : insert x (insert y Z) = insert y (insert x Z) := by ext w; simp [or_left_comm]
    have case' : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticFree g))
        (insert (internalSetSyntacticFree (internalSetAnd g p)) (internalSetShiftSequent Δ))) := by
      rw [hFree,swap]
      exact gpCase
    have eCase := case'.exs_congr_context hg hgp hΔ
    have eTotal := total.weaken ((hΔ.insert hE).insert hEg) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · simp [Δ,hx])
    rw [swap]
    exact eTotal.cut eCase (hΔ.insert hE) hEg

end InternalSetSignedEquivalenceIn

/-- q,w,v: q is the assignment obtained by prepending w to v.
This graph is total for all w,v, with no carrier or typing premise. -/
def intrinsicPrependWitnessBody : Semisentence ℒₛₑₜ 3 :=
  f“q w v. !internalSetIntrinsicPrepend.dfn q w v”

theorem zf_proves_intrinsicPrepend_total : 𝗭𝗙 ⊢ ∀⁰* (∃⁰ intrinsicPrependWitnessBody) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,intrinsicPrependWitnessBody]

noncomputable def nativeIntrinsicPrependWitnessBody (b : V) : V :=
  internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap 1 (quoteSetSemisentence intrinsicPrependWitnessBody)

/-- The intrinsic extension of an arbitrary assignment has a positive
existence certificate in the native sequent, before choosing any term for it. -/
theorem nativeIntrinsicPrependWitness_exists {Γ b : V} (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (2 : V)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetExs (nativeIntrinsicPrependWitnessBody b)) Γ) := by
  have he := nativeZFRule_replay _ zf_proves_intrinsicPrepend_total hΓ hb
  unfold nativeRuleInstance internalSetSubst at he
  change InternalSetTaitProvable _ (insert (internalSetSubstAt _ _ _ _ (0 : V)
    (internalSetExs (quoteSetSemisentence intrinsicPrependWitnessBody))) _) at he
  rw [internalSetSubstAt_exs zero_mem_ω] at he
  exact he

/-- Native witness elimination for the existential assignment extension
in both tagged quantifier clauses. Unrelated assignments in Γ are retained. -/
theorem InternalSetSignedEquivalenceIn.exs_intrinsicPrepend {Γ b p q : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (2 : V))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hq : IsInternalSetOpenFormula q)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticFree (nativeIntrinsicPrependWitnessBody b))) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (internalSetExs (internalSetAnd (nativeIntrinsicPrependWitnessBody b) p)) q := by
  have he := nativeIntrinsicPrependWitness_exists hΓ hb
  have hg := (isInternalSetFormula_exs_iff.mp (he.sequent.2 (internalSetExs (nativeIntrinsicPrependWitnessBody b)) (by simp))).2
  exact exs_total_graph hg hp hq he ih

end LO.FirstOrder.SetTheory
