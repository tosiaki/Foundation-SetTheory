module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedProofs
public import Foundation.FirstOrder.SetTheory.InternalSetSchematicProgramInvariant
public import Foundation.FirstOrder.SetTheory.InternalSetCodeName
public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameGrammar

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Two binary marker predicates and an independent unary name. They can
receive three unrelated native formulas, even at nonstandard depths. -/
abbrev RankMarkerSlots (n : ℕ) :=
  (Language.SingleSetRelation 2 n ⊕ Language.SingleSetRelation 2 n) ⊕ Language.SingleSetRelation 1 n
local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

def rankMarkerPrevious : Semisentence L 2 := .rel (.inr (.inl (.inl ⟨rfl⟩))) ![#0,#1]
def rankMarkerFollowing : Semisentence L 2 := .rel (.inr (.inl (.inr ⟨rfl⟩))) ![#0,#1]
def rankMarkerNumeral : Semisentence L 1 := .rel (.inr (.inr ⟨rfl⟩)) ![#0]

/-- An existential presentation of the successor using the same pure
successor relation as the canonical unary name. -/
def rankMarkerNumeralSucc : Semisentence L 1 :=
  let S := isSucc.lMap ι
  “b. ∃ a, !rankMarkerNumeral a ∧ !S b a”

def rankMarkerAgree (P : Semisentence L 2) (N : Semisentence L 1) : Sentence L :=
  “∀ ε a, !P ε a ↔ !N a”

def rankMarkerRecursion : Sentence L :=
  let S := succ.dfn.lMap ι
  “∀ ε b, !rankMarkerFollowing ε b ↔ ∃ a, !rankMarkerPrevious ε a ∧ !S b a”

/-- Rank transport is an ordinary theorem of expanded ZF, rather than
a semantic reflection principle for the three actual formulas. -/
theorem expandedZF_proves_rankMarkerCongruence :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ rankMarkerRecursion ➝
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral ➝
        rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have hs (e : Fin 2 → M) : Semiformula.Eval (standardStructure M) e Empty.elim isSucc ↔ e 0 = succ (e 1) := by
    rw [val_isSucc_iff]
    exact ⟨fun h ↦ mem_ext_iff.mpr fun x ↦ (h x).trans mem_succ_iff.symm,fun h x ↦ h ▸ mem_succ_iff⟩
  let B := fun (x y : M) ↦ s.rel (.inr (.inl (.inl ⟨rfl⟩))) ![x,y]
  let D := fun (x y : M) ↦ s.rel (.inr (.inl (.inr ⟨rfl⟩))) ![x,y]
  let N := fun (x : M) ↦ s.rel (.inr (.inr ⟨rfl⟩)) ![x]
  letI : L-relation[M] B via rankMarkerPrevious := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) Matrix.fun_eq_vec_two).to_iff⟩
  letI : L-relation[M] D via rankMarkerFollowing := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) Matrix.fun_eq_vec_two).to_iff⟩
  letI : L-predicate[M] N via rankMarkerNumeral := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) Matrix.fun_eq_vec_one).to_iff⟩
  letI : L-predicate[M] (fun b ↦ ∃ a, N a ∧ b = succ a) via rankMarkerNumeralSucc :=
    ⟨fun e ↦ by simp [rankMarkerNumeralSucc,Semiformula.eval_lMap,hr,hs]⟩
  simp only [Semantics.Imp.models_imply]
  simp [models_iff,rankMarkerRecursion,rankMarkerAgree,Semiformula.eval_lMap,hr]
  intro hrec heq ε b
  simp only [hrec ε b,heq ε]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def rankMarkerBodies (prev next name : V) {n : ℕ} : RankMarkerSlots n → V
  | .inl (.inl _) => prev
  | .inl (.inr _) => next
  | .inr _ => name

theorem rankMarkerBodies_typed {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name)
    {n : ℕ} (a : RankMarkerSlots n) :
    IsInternalSetFormula (∅ : V) (n : V) (rankMarkerBodies prev next name a) := by
  rcases a with ((a | a) | a)
  · exact a.down ▸ hp
  · exact a.down ▸ hq
  · exact a.down ▸ hn

/-- With the previous and next marker projections and the canonical
name as independent inputs, turn the two native proof premises into
a proof of exact agreement with the successor name presentation. -/
theorem nativeRankMarkerCongruence {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)
    InternalSetZFProvable (I.value (rankMarkerRecursion : SyntacticFormula L)) →
      InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula L)) →
      InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc : SyntacticFormula L)) := by
  intro I hr h
  have hh := expandedSetZFTheory_replay (rankMarkerBodies prev next name)
    (rankMarkerBodies_typed hp hq hn) expandedZF_proves_rankMarkerCongruence
  change InternalSetZFProvable (I.value ((rankMarkerRecursion ➝
    (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral ➝ rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc) :
      Sentence L) : SyntacticFormula L)) at hh
  rw [I.value_sentence_imp,I.value_sentence_imp] at hh
  exact (hh.modusPonens hr).modusPonens h

/-- A derivation of the inductive inference at *any internal index*, with
the actual two consecutive rank projections and the independently generated
canonical name of k as its three inputs. This only establishes the
inference, not its premises. -/
theorem nativeRankMarkerIterationInference {start : V}
    (hstart : IsInternalSetFormula (∅ : V) (4 : V) start) {k : V} (hk : k ∈ (ω : V)) :
    let g := schematicPredicateIteration constructibleRankTaggedStep start
    let prev := schematicPredicateStep rankTaggedRank (value g k)
    let next := schematicPredicateStep rankTaggedRank (value g (succ k))
    let name := internalSetCodeName k
    let hp := schematicPredicateStep_typed rankTaggedRank (schematicPredicateIteration_typed _ hstart k hk)
    let hq := schematicPredicateStep_typed rankTaggedRank (schematicPredicateIteration_typed _ hstart _ (ω_succ_closed hk))
    let I := nativeSetExpansion (rankMarkerBodies prev next name)
      (rankMarkerBodies_typed hp hq (internalSetCodeName_formula k))
    InternalSetZFProvable (I.value ((rankMarkerRecursion ➝
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral ➝ rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc) :
        Sentence L) : SyntacticFormula L)) := by
  intro g prev next name hp hq I
  exact expandedSetZFTheory_replay _ _ expandedZF_proves_rankMarkerCongruence

end LO.FirstOrder.SetTheory
