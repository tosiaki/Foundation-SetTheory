module

public import Foundation.FirstOrder.SetTheory.InternalSetParametricExpansionGraph
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedMarkerIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
local notation "L" => Language.setWithRelations RankMarkerSlots

/-- The slots used to compare a four-place truth row with an independently
generated numeral. The input z is the pair (row,k), not its interpretation. -/
def rankMarkerCertificateSlots {n : ℕ} : RankMarkerSlots n → Semisentence ℒₛₑₜ 2
  | .inl _ => f“p z. !(schematicPredicateStep.dfn rankTaggedRank) p (!kpair.π₁.dfn z)”
  | .inr _ => f“p z. !internalSetCodeName.dfn p (!kpair.π₂.dfn z)”

def rankMarkerCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  parametricExpansionGraph rankMarkerCertificateSlots
    (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula L)

/-- The assertion used in *object-language* induction is derivability, not
a satisfaction predicate for arbitrary native formulas in the universe. -/
def rankMarkerCertificateFormula : Semisentence ℒₛₑₜ 2 :=
  f“R k. ∃ q, !rankMarkerCertificateGraph q (!kpair.dfn R k) ∧ !InternalSetZFProvable.dfn q”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
def HasRankMarkerCertificate (R k : V) : Prop := V ⊧/![R,k] rankMarkerCertificateFormula

instance hasRankMarkerCertificate_defined :
    ℒₛₑₜ-relation[V] HasRankMarkerCertificate via rankMarkerCertificateFormula :=
  ⟨fun e ↦ by rw [show e = ![e 0,e 1] from Matrix.fun_eq_vec_two]; rfl⟩

instance hasRankMarkerCertificate_definable : ℒₛₑₜ-relation[V] HasRankMarkerCertificate :=
  hasRankMarkerCertificate_defined.to_definable

/-- The code proved by a certificate, with no restriction on k being an
external numeral. Changing the unused following-marker slot does not affect
the test: it mentions only the previous marker and the numeral. -/
theorem hasRankMarkerCertificate_iff {R k extra : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (he : IsInternalSetFormula (∅ : V) (2 : V) extra) :
    let M := schematicPredicateStep rankTaggedRank R
    let I := nativeSetExpansion (rankMarkerBodies M extra (internalSetCodeName k))
      (rankMarkerBodies_typed (schematicPredicateStep_typed rankTaggedRank hR) he (internalSetCodeName_formula k))
    HasRankMarkerCertificate R k ↔ InternalSetZFProvable
      (I.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula L)) := by
  intro M I
  have ht := schematicPredicateStep_typed rankTaggedRank hR
  let J := nativeSetExpansion (rankMarkerBodies M M (internalSetCodeName k))
    (rankMarkerBodies_typed ht ht (internalSetCodeName_formula k))
  have hslot {n : ℕ} (a : RankMarkerSlots n) (p : V) :
      (V ⊧/![p,⟨R,k⟩ₖ] (rankMarkerCertificateSlots a)) ↔
      p = rankMarkerBodies M M (internalSetCodeName k) a := by
    rcases a with (a|a)
    · cases a <;> simp [rankMarkerCertificateSlots,rankMarkerBodies,M]
    · simp [rankMarkerCertificateSlots,rankMarkerBodies]
  let test := (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula L)
  have hgraph (q : V) : (V ⊧/![q,⟨R,k⟩ₖ] rankMarkerCertificateGraph) ↔ q = J.value test :=
    eval_parametricExpansionGraph rankMarkerCertificateSlots _ _ hslot test q
  have hcode : J.value test = I.value test := by rfl
  simp [HasRankMarkerCertificate,rankMarkerCertificateFormula,hgraph,hcode,test]

end LO.FirstOrder.SetTheory
