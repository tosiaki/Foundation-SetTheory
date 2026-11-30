module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
open SetSyntaxQuotation

def InternalSetLogicalLeaf (p : V) : Prop :=
  p = internalSetVerum ∨ p = internalSetFalsum ∨
    ∃ r t u, p = internalSetRel r t u ∨ p = internalSetNRel r t u

/-- Bound on logical depth only. Neither a term payload nor a free-name
index is charged a level. This shape predicate is used alongside grammar,
not as a substitute for validating native variables and relation tags. -/
def InternalSetLogicalDepthLE : ℕ → V → Prop
  | 0, p => InternalSetLogicalLeaf p
  | d+1, p => InternalSetLogicalLeaf p ∨
      (∃ a b, (p = internalSetAnd a b ∨ p = internalSetOr a b) ∧
        InternalSetLogicalDepthLE d a ∧ InternalSetLogicalDepthLE d b) ∨
      (∃ a, (p = internalSetAll a ∨ p = internalSetExs a) ∧ InternalSetLogicalDepthLE d a)

def InternalSetLogicalLeaf.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  !internalSetVerum.dfn p ∨ !internalSetFalsum.dfn p ∨
    ∃ r t u, !internalSetRel.dfn p r t u ∨ !internalSetNRel.dfn p r t u”

/-- Each standard depth gives a fixed unary formula of set theory. -/
def InternalSetLogicalDepthLE.dfn : ℕ → Semisentence ℒₛₑₜ 1
  | 0 => InternalSetLogicalLeaf.dfn
  | d+1 => f“p. !InternalSetLogicalLeaf.dfn p ∨
      (∃ a b, (!internalSetAnd.dfn p a b ∨ !internalSetOr.dfn p a b) ∧
        !(InternalSetLogicalDepthLE.dfn d) a ∧ !(InternalSetLogicalDepthLE.dfn d) b) ∨
      (∃ a, (!internalSetAll.dfn p a ∨ !internalSetExs.dfn p a) ∧ !(InternalSetLogicalDepthLE.dfn d) a)”

omit [V ⊧ₘ* 𝗭𝗙] in
instance InternalSetLogicalLeaf.defined : ℒₛₑₜ-predicate[V] InternalSetLogicalLeaf via InternalSetLogicalLeaf.dfn :=
  ⟨fun v ↦ by simp [InternalSetLogicalLeaf.dfn,InternalSetLogicalLeaf]⟩

omit [V ⊧ₘ* 𝗭𝗙] in
instance InternalSetLogicalDepthLE.defined (d : ℕ) :
    ℒₛₑₜ-predicate[V] (InternalSetLogicalDepthLE d) via (InternalSetLogicalDepthLE.dfn d) := by
  induction d with
  | zero => exact InternalSetLogicalLeaf.defined (V := V)
  | succ d ih =>
    letI := ih
    exact ⟨fun v ↦ by simp [InternalSetLogicalDepthLE.dfn,InternalSetLogicalDepthLE]⟩

private abbrev NameList (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] :=
  List {x : V // x ∈ (ω : V)}

private def CoversNames (c : ℕ → V) (s : NameList V) : Prop :=
  ∀ x ∈ s, ∃ i, c i = x.val

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem CoversNames.parts {c : ℕ → V} {s t : NameList V} (h : CoversNames c (s ++ t)) :
    CoversNames c s ∧ CoversNames c t :=
  ⟨fun x hx ↦ h x (List.mem_append_left _ hx),fun x hx ↦ h x (List.mem_append_right _ hx)⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_skeleton {n : ℕ} {t : V} (ht : IsInternalSetTerm (ω : V) (n : V) t) :
    ∃ s : NameList V, ∀ c : ℕ → V, CoversNames c s →
      ∃ u : SyntacticSemiterm ℒₛₑₜ n, t = quoteTerm setFuncCode c u := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n _).mp hi
    exact ⟨[],fun _ _ ↦ ⟨.bvar j,rfl⟩⟩
  · refine ⟨[⟨i,hi⟩],?_⟩
    intro c hc
    obtain ⟨j,hj⟩ := hc ⟨i,hi⟩ (List.mem_singleton_self _)
    exact ⟨.fvar j,congrArg internalSetFvar hj.symm⟩

private def HasSkeleton (n : ℕ) (p : V) : Prop :=
  ∃ s : NameList V, ∀ c : ℕ → V, CoversNames c s →
    ∃ φ : SyntacticSemiformula ℒₛₑₜ n, p = quoteFormula setFuncCode setRelCode c φ

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem rel_skeleton {r : V} (hr : r ∈ (2 : V)) :
    ∃ R : (ℒₛₑₜ).Rel 2, r = setRelCode 2 R := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 2 _).mp hr
  fin_cases i
  · exact ⟨.eq,rfl⟩
  · exact ⟨.mem,rfl⟩

private theorem leaf_skeleton {n : ℕ} {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hl : InternalSetLogicalLeaf p) : HasSkeleton n p := by
  rcases hl with rfl | rfl | ⟨r,t,u,rfl | rfl⟩
  · exact ⟨[],fun _ _ ↦ ⟨⊤,rfl⟩⟩
  · exact ⟨[],fun _ _ ↦ ⟨⊥,rfl⟩⟩
  · obtain ⟨_,hr,ht,hu⟩ := isInternalSetFormula_rel_iff.mp hp
    obtain ⟨R,rfl⟩ := rel_skeleton hr
    obtain ⟨s,hs⟩ := term_skeleton ht
    obtain ⟨t',ht'⟩ := term_skeleton hu
    refine ⟨s ++ t',?_⟩
    intro c hc
    obtain ⟨x,rfl⟩ := hs c hc.parts.1
    obtain ⟨y,rfl⟩ := ht' c hc.parts.2
    exact ⟨.rel R ![x,y],rfl⟩
  · obtain ⟨_,hr,ht,hu⟩ := isInternalSetFormula_nrel_iff.mp hp
    obtain ⟨R,rfl⟩ := rel_skeleton hr
    obtain ⟨s,hs⟩ := term_skeleton ht
    obtain ⟨t',ht'⟩ := term_skeleton hu
    refine ⟨s ++ t',?_⟩
    intro c hc
    obtain ⟨x,rfl⟩ := hs c hc.parts.1
    obtain ⟨y,rfl⟩ := ht' c hc.parts.2
    exact ⟨.nrel R ![x,y],rfl⟩

private theorem depth_skeleton (d n : ℕ) {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hd : InternalSetLogicalDepthLE d p) : HasSkeleton n p := by
  induction d generalizing n p with
  | zero => exact leaf_skeleton hp hd
  | succ d ih =>
    rcases hd with hl | ⟨a,b,hab,ha,hb⟩ | ⟨a,ha',ha⟩
    · exact leaf_skeleton hp hl
    · rcases hab with rfl | rfl
      · obtain ⟨s,hs⟩ := ih n (isInternalSetFormula_and_iff.mp hp).1 ha
        obtain ⟨t,ht⟩ := ih n (isInternalSetFormula_and_iff.mp hp).2 hb
        refine ⟨s ++ t,?_⟩
        intro c hc
        obtain ⟨φ,rfl⟩ := hs c hc.parts.1
        obtain ⟨ψ,rfl⟩ := ht c hc.parts.2
        exact ⟨φ ⋏ ψ,rfl⟩
      · obtain ⟨s,hs⟩ := ih n (isInternalSetFormula_or_iff.mp hp).1 ha
        obtain ⟨t,ht⟩ := ih n (isInternalSetFormula_or_iff.mp hp).2 hb
        refine ⟨s ++ t,?_⟩
        intro c hc
        obtain ⟨φ,rfl⟩ := hs c hc.parts.1
        obtain ⟨ψ,rfl⟩ := ht c hc.parts.2
        exact ⟨φ ⋎ ψ,rfl⟩
    · rcases ha' with rfl | rfl
      · obtain ⟨s,hs⟩ := ih (n+1) (by simpa only [num_succ_def] using (isInternalSetFormula_all_iff.mp hp).2) ha
        refine ⟨s,fun c hc ↦ ?_⟩
        obtain ⟨φ,rfl⟩ := hs c hc
        exact ⟨∀⁰ φ,rfl⟩
      · obtain ⟨s,hs⟩ := ih (n+1) (by simpa only [num_succ_def] using (isInternalSetFormula_exs_iff.mp hp).2) ha
        refine ⟨s,fun c hc ↦ ?_⟩
        obtain ⟨φ,rfl⟩ := hs c hc
        exact ⟨∃⁰ φ,rfl⟩

/-- A fixed standard depth of connectives suffices; none of the free names
has to be standard. A single map of names works for the entire formula,
including both children of every binary connective. -/
theorem InternalSetLogicalDepthLE.exists_quoteFormulaWithNames {d n : ℕ} {p : V}
    (hd : InternalSetLogicalDepthLE d p) (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ c : ℕ → V, (∀ i, c i ∈ (ω : V)) ∧ ∃ φ : SyntacticSemiformula ℒₛₑₜ n,
      p = quoteFormula setFuncCode setRelCode c φ := by
  obtain ⟨s,hs⟩ := depth_skeleton d n hp hd
  let name (i : ℕ) : {x : V // x ∈ (ω : V)} := s[i]?.getD ⟨0,zero_mem_ω⟩
  refine ⟨fun i ↦ (name i).val,fun i ↦ (name i).property,hs _ ?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i,by simp [name,hi]⟩

end LO.FirstOrder.SetTheory
