module

public import Foundation.FirstOrder.SetTheory.InternalGodelSuppliedEnumerators
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedHistoryConsumers
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
open scoped Classical

/- Supplied operation substitution uses the existing deterministic compiler.
   The opcode is native data; only the five literal branch labels are external.
   The seed is an ordinary parameter and need not be hereditarily finite. -/

private def suppliedOperationWitness (φ : Fin 5 → Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    (boundedInternalSetGuardedHistoryOutputWitness (φ i)).subst ![#0,#2,#3,#4,#5]

private theorem supplied_disj_bounded {r : ℕ} (φ : Fin r → Semisentence ℒₛₑₜ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction r with
  | zero => exact .falsum
  | succ r ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem suppliedOperationWitness_bounded (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (suppliedOperationWitness φ) :=
  supplied_disj_bounded _ (fun i ↦ .and (boundedNumeralGraph_membershipBounded _ _)
    ((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded (hφ i)).subst _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_suppliedOperationWitness_iff (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (e : Fin 6 → V) :
    V ⊧/e (suppliedOperationWitness φ) ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5] (boundedInternalSetGuardedHistoryOutputWitness (φ i)) := by
  have hSub (i : Fin 5) :
      V ⊧/e ((boundedInternalSetGuardedHistoryOutputWitness (φ i)).subst ![#0,#2,#3,#4,#5]) ↔
        V ⊧/![e 0,e 2,e 3,e 4,e 5] (boundedInternalSetGuardedHistoryOutputWitness (φ i)) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun j ↦ (![#0,#2,#3,#4,#5] j :
        Semiterm ℒₛₑₜ Empty 6).valm V e Empty.elim) = ![e 0,e 2,e 3,e 4,e 5] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  simp only [suppliedOperationWitness,Matrix.disj_hom_prop,
    LogicalConnective.HomClass.map_and,eval_boundedNumeralGraph_iff,Semiterm.val_bvar,LogicalConnective.Prop.and_eq,hSub]

/-- Explicit finite opcode dispatch on the actual guarded output. Invalid
labels return fixed false syntax; accepted witnesses always have valid labels. -/
private noncomputable def suppliedOperationOutput
    (G : Fin 5 → V → V → V → V) (o q d p : V) : V :=
  if o = 0 then G 0 q d p else if o = 1 then G 1 q d p
    else if o = 2 then G 2 q d p else if o = 3 then G 3 q d p
    else if o = 4 then G 4 q d p else internalSetFalsum

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem suppliedOperationOutput_eq_fixed
    (G : Fin 5 → V → V → V → V) (i : Fin 5) (q d p : V) :
    suppliedOperationOutput G (i.val : V) q d p = G i q d p := by
  have hNe (a b : ℕ) (h : a ≠ b) : (a : V) ≠ (b : V) :=
    (SetSyntaxQuotation.natCode_eq_iff a b).not.mpr h
  fin_cases i
  · change suppliedOperationOutput G (0 : V) q d p = G 0 q d p
    unfold suppliedOperationOutput
    rw [if_pos rfl]
  · change suppliedOperationOutput G (1 : V) q d p = G 1 q d p
    have h0 : (1 : V) ≠ (0 : V) := hNe 1 0 (by decide)
    unfold suppliedOperationOutput
    rw [if_neg h0,if_pos rfl]
  · change suppliedOperationOutput G (2 : V) q d p = G 2 q d p
    have h0 : (2 : V) ≠ (0 : V) := hNe 2 0 (by decide)
    have h1 : (2 : V) ≠ (1 : V) := hNe 2 1 (by decide)
    unfold suppliedOperationOutput
    rw [if_neg h0,if_neg h1,if_pos rfl]
  · change suppliedOperationOutput G (3 : V) q d p = G 3 q d p
    have h0 : (3 : V) ≠ (0 : V) := hNe 3 0 (by decide)
    have h1 : (3 : V) ≠ (1 : V) := hNe 3 1 (by decide)
    have h2 : (3 : V) ≠ (2 : V) := hNe 3 2 (by decide)
    unfold suppliedOperationOutput
    rw [if_neg h0,if_neg h1,if_neg h2,if_pos rfl]
  · change suppliedOperationOutput G (4 : V) q d p = G 4 q d p
    have h0 : (4 : V) ≠ (0 : V) := hNe 4 0 (by decide)
    have h1 : (4 : V) ≠ (1 : V) := hNe 4 1 (by decide)
    have h2 : (4 : V) ≠ (2 : V) := hNe 4 2 (by decide)
    have h3 : (4 : V) ≠ (3 : V) := hNe 4 3 (by decide)
    unfold suppliedOperationOutput
    rw [if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos rfl]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem supplied_operation_ite_definable {m : ℕ}
    (P : (Fin m → V) → Prop) (f g : (Fin m → V) → V)
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ (fun v ↦ if P v then f v else g v) := by
  classical
  apply (((hP.retraction Fin.succ).and hf).or
    ((hP.retraction Fin.succ).not.and hg)).of_iff
  intro v
  by_cases h : P (v ·.succ) <;> simp only [h,if_pos,if_neg,true_and,false_and,
    not_true_eq_false,not_false_eq_true,or_false,false_or]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem suppliedOperationOutput_definable
    (G : Fin 5 → V → V → V → V)
    (hG : ∀ i, ℒₛₑₜ-function₃[V] (G i)) :
    ℒₛₑₜ-function₄[V] (suppliedOperationOutput G) := by
  have hBranch (i : Fin 5) : Language.DefinableFunction ℒₛₑₜ
      (fun v : Fin 4 → V ↦ G i (v 1) (v 2) (v 3)) := by
    letI := hG i
    exact Language.DefinableFunction₃.comp (F := G i)
      (.projection 1) (.projection 2) (.projection 3)
  have hTest (a : V) : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V ↦ v 0 = a) :=
    Language.DefinableRel.comp (.projection 0) (.const a)
  exact supplied_operation_ite_definable _ _ _ (hTest 0) (hBranch 0)
    (supplied_operation_ite_definable _ _ _ (hTest 1) (hBranch 1)
      (supplied_operation_ite_definable _ _ _ (hTest 2) (hBranch 2)
        (supplied_operation_ite_definable _ _ _ (hTest 3) (hBranch 3)
          (supplied_operation_ite_definable _ _ _ (hTest 4) (hBranch 4) (.const internalSetFalsum)))))

/-- The supplied binary operation compiler, on one requested native depth. -/
noncomputable def internalGodelBinaryOperationSubstitution (o q d p : V) : V :=
  by
    classical
    let E := internalGodelSuppliedBinaryEnumeratorFixed (V := V)
    exact if o = 0 then internalSetGuardedEliminationPackedAt (E 0) q d p
      else if o = 1 then internalSetGuardedEliminationPackedAt (E 1) q d p
      else if o = 2 then internalSetGuardedEliminationPackedAt (E 2) q d p
      else if o = 3 then internalSetGuardedEliminationPackedAt (E 3) q d p
      else if o = 4 then internalSetGuardedEliminationPackedAt (E 4) q d p
      else internalSetFalsum

instance internalGodelBinaryOperationSubstitution.definable :
    ℒₛₑₜ-function₄[V] internalGodelBinaryOperationSubstitution :=
  suppliedOperationOutput_definable
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed i))
    (fun i ↦ internalSetGuardedEliminationPackedAt.definable
      (E := internalGodelSuppliedBinaryEnumeratorFixed i))

theorem internalGodelBinaryOperationSubstitution_eq_fixed (i : Fin 5) (q d p : V) :
    internalGodelBinaryOperationSubstitution (i.val : V) q d p =
      internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed i) q d p :=
  suppliedOperationOutput_eq_fixed
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed i)) i q d p

/-- Literal six-variable matrix in the order y,opcode,seed,source,depth,W.
It rejects invalid labels, and contains the whole sparse-history certificate. -/
def boundedInternalGodelBinaryOperationSubstitutionWitness : Semisentence ℒₛₑₜ 6 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    (boundedInternalSetGuardedHistoryOutputWitness
      (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i)).subst ![#0,#2,#3,#4,#5]

theorem boundedInternalGodelBinaryOperationSubstitutionWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelBinaryOperationSubstitutionWitness :=
  suppliedOperationWitness_bounded boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelBinaryOperationSubstitutionWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelBinaryOperationSubstitutionWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5]
          (boundedInternalSetGuardedHistoryOutputWitness (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i)) :=
  eval_suppliedOperationWitness_iff boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness e

/-- Raw soundness has no seed typing or HF premise and identifies the full
actual syntax output, not merely a semantically equivalent formula. -/
theorem boundedInternalGodelBinaryOperationSubstitutionWitness_sound {y o q p d W : V}
    (h : V ⊧/![y,o,q,p,d,W] boundedInternalGodelBinaryOperationSubstitutionWitness) :
    o ∈ (5 : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalGodelBinaryOperationSubstitution o q d p := by
  obtain ⟨i,rfl,h⟩ := (eval_boundedInternalGodelBinaryOperationSubstitutionWitness_iff _).mp h
  obtain ⟨hp,hd,hy⟩ := boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource
    (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i) h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,hp,hd,
    (internalGodelBinaryOperationSubstitution_eq_fixed i q d p).symm ▸ hy⟩

/-- Bounded output grammar at every native depth, independently of finite
production support. The original source grammar is retained, not promoted. -/
theorem internalGodelBinaryOperationSubstitution_boundedAt {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelBinaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_boundedAt
    (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i) hn ht hd hp

/-- Actual output HF requires only pointwise ordinary-name HF; neither the
marker nor the whole names set is required to be HF by this theorem. -/
theorem internalGodelBinaryOperationSubstitution_mem_cumulativeHierarchy_omega {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelBinaryOperationSubstitution_boundedAt ho hn ht hd hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- Completeness retains typed bounded source, actual tail HF and native
depth. Neither marker HF nor any local set theory is assumed. -/
theorem internalGodelBinaryOperationSubstitution_complete {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p,
        o,internalSetGuardedEliminationSeed s X n t,p,d,W] boundedInternalGodelBinaryOperationSubstitutionWitness := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  obtain ⟨W,hW,h⟩ := internalSetGuardedHistoryOutput_complete_of_boundedSource
    (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i) (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i)
    hn ht hTail hpHF hd hp
  refine ⟨W,hW,(eval_boundedInternalGodelBinaryOperationSubstitutionWitness_iff _).mpr ⟨i,rfl,?_⟩⟩
  simpa only [internalGodelBinaryOperationSubstitution_eq_fixed,internalSetGuardedEliminationAt] using h

theorem internalGodelBinaryOperationSubstitution_eq_iff_hf_bounded_certificate {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (y : V) :
    y = internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,o,internalSetGuardedEliminationSeed s X n t,p,d,W] boundedInternalGodelBinaryOperationSubstitutionWitness := by
  constructor
  · rintro rfl
    exact internalGodelBinaryOperationSubstitution_complete ho hn ht hTail hpHF hd hp
  · rintro ⟨W,_hW,h⟩
    exact (boundedInternalGodelBinaryOperationSubstitutionWitness_sound h).2.2.2

/-- The depth-zero compiler removes exactly the distinguished free hole.
Ordinary free names are unchanged; only operation argument bound variables lift. -/
theorem internalGodelBinaryOperationSubstitution_eliminates {o s X n t p : V}
    (ho : o ∈ (5 : V)) (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) :
    IsInternalSetOperationElimination
      (fun w ↦ internalGodelBinaryValue o (w ‘ 0) (w ‘ 1))
      s X n t p (internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) 0 p) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ internalGodelBinaryValue (i.val : V) (w ‘ 0) (w ‘ 1)) := Language.DefinableFunction₃.comp (.const (i.val : V)) (by definability) (by definability)
  rw [internalGodelBinaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_eliminates (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i) hp ht

/-- Existential closure only of the finite history support, not of a syntax
program or a semantic choice of formula. Parameters y,opcode,seed,source,depth. -/
def internalGodelBinaryOperationSubstitutionVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ (boundedInternalGodelBinaryOperationSubstitutionWitness.subst ![#1,#2,#3,#4,#5,#0])

theorem evalInSet_internalGodelBinaryOperationSubstitutionVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelBinaryOperationSubstitutionVerifier →
      e 1 ∈ (5 : V) ∧ e 3 ∈ cumulativeHierarchy (ω : V) ∧ e 4 ∈ (ω : V) ∧
        e 0 = internalGodelBinaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  intro h
  simp only [internalGodelBinaryOperationSubstitutionVerifier,evalInSet_exs_iff] at h
  obtain ⟨W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hActual := ((boundedInternalGodelBinaryOperationSubstitutionWitness_membershipBounded.subst _).evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
      Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) =
      ![e 0,e 1,e 2,e 3,e 4,W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalGodelBinaryOperationSubstitutionWitness_sound hActual

theorem evalInSet_internalGodelBinaryOperationSubstitutionVerifier_of_hf_subset {M s X n t : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (ho : e 1 ∈ (5 : V))
    (hSeed : e 2 = internalSetGuardedEliminationSeed s X n t)
    (hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hTail : kpair.π₂ (e 2) ∈ cumulativeHierarchy (ω : V))
    (hpHF : e 3 ∈ cumulativeHierarchy (ω : V)) (hd : e 4 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 2) (e 4)) (e 3)) :
    evalInSet M e Empty.elim internalGodelBinaryOperationSubstitutionVerifier ↔
      e 0 = internalGodelBinaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  constructor
  · intro h
    exact (evalInSet_internalGodelBinaryOperationSubstitutionVerifier_sound hM e he h).2.2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e 4)) (e 3) :=
      hSeed ▸ hp
    obtain ⟨W,hW,hAccept⟩ := (internalGodelBinaryOperationSubstitution_eq_iff_hf_bounded_certificate
      ho hn ht hTail' hpHF hd hp' (e 0)).mp (hSeed ▸ hy)
    rw [← hSeed] at hAccept
    have hActual : V ⊧/(W :> e) (boundedInternalGodelBinaryOperationSubstitutionWitness.subst ![#1,#2,#3,#4,#5,#0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
          Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) =
          ![e 0,e 1,e 2,e 3,e 4,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalGodelBinaryOperationSubstitutionVerifier,evalInSet_exs_iff]
    refine ⟨W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact ((boundedInternalGodelBinaryOperationSubstitutionWitness_membershipBounded.subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

/-- The supplied unary operation compiler, on one requested native depth. -/
noncomputable def internalGodelUnaryOperationSubstitution (o q d p : V) : V :=
  by
    classical
    let E := internalGodelSuppliedUnaryEnumeratorFixed (V := V)
    exact if o = 0 then internalSetGuardedEliminationPackedAt (E 0) q d p
      else if o = 1 then internalSetGuardedEliminationPackedAt (E 1) q d p
      else if o = 2 then internalSetGuardedEliminationPackedAt (E 2) q d p
      else if o = 3 then internalSetGuardedEliminationPackedAt (E 3) q d p
      else if o = 4 then internalSetGuardedEliminationPackedAt (E 4) q d p
      else internalSetFalsum

instance internalGodelUnaryOperationSubstitution.definable :
    ℒₛₑₜ-function₄[V] internalGodelUnaryOperationSubstitution :=
  suppliedOperationOutput_definable
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed i))
    (fun i ↦ internalSetGuardedEliminationPackedAt.definable
      (E := internalGodelSuppliedUnaryEnumeratorFixed i))

theorem internalGodelUnaryOperationSubstitution_eq_fixed (i : Fin 5) (q d p : V) :
    internalGodelUnaryOperationSubstitution (i.val : V) q d p =
      internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed i) q d p :=
  suppliedOperationOutput_eq_fixed
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed i)) i q d p

/-- Literal six-variable matrix in the order y,opcode,seed,source,depth,W.
It rejects invalid labels, and contains the whole sparse-history certificate. -/
def boundedInternalGodelUnaryOperationSubstitutionWitness : Semisentence ℒₛₑₜ 6 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    (boundedInternalSetGuardedHistoryOutputWitness
      (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i)).subst ![#0,#2,#3,#4,#5]

theorem boundedInternalGodelUnaryOperationSubstitutionWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelUnaryOperationSubstitutionWitness :=
  suppliedOperationWitness_bounded boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelUnaryOperationSubstitutionWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelUnaryOperationSubstitutionWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0,e 2,e 3,e 4,e 5]
          (boundedInternalSetGuardedHistoryOutputWitness (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i)) :=
  eval_suppliedOperationWitness_iff boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness e

/-- Raw soundness has no seed typing or HF premise and identifies the full
actual syntax output, not merely a semantically equivalent formula. -/
theorem boundedInternalGodelUnaryOperationSubstitutionWitness_sound {y o q p d W : V}
    (h : V ⊧/![y,o,q,p,d,W] boundedInternalGodelUnaryOperationSubstitutionWitness) :
    o ∈ (5 : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalGodelUnaryOperationSubstitution o q d p := by
  obtain ⟨i,rfl,h⟩ := (eval_boundedInternalGodelUnaryOperationSubstitutionWitness_iff _).mp h
  obtain ⟨hp,hd,hy⟩ := boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource
    (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i) h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩,hp,hd,
    (internalGodelUnaryOperationSubstitution_eq_fixed i q d p).symm ▸ hy⟩

/-- Bounded output grammar at every native depth, independently of finite
production support. The original source grammar is retained, not promoted. -/
theorem internalGodelUnaryOperationSubstitution_boundedAt {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelUnaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_boundedAt
    (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i) hn ht hd hp

/-- Actual output HF requires only pointwise ordinary-name HF; neither the
marker nor the whole names set is required to be HF by this theorem. -/
theorem internalGodelUnaryOperationSubstitution_mem_cumulativeHierarchy_omega {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelUnaryOperationSubstitution_boundedAt ho hn ht hd hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- Completeness retains typed bounded source, actual tail HF and native
depth. Neither marker HF nor any local set theory is assumed. -/
theorem internalGodelUnaryOperationSubstitution_complete {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p,
        o,internalSetGuardedEliminationSeed s X n t,p,d,W] boundedInternalGodelUnaryOperationSubstitutionWitness := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  obtain ⟨W,hW,h⟩ := internalSetGuardedHistoryOutput_complete_of_boundedSource
    (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i) (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i)
    hn ht hTail hpHF hd hp
  refine ⟨W,hW,(eval_boundedInternalGodelUnaryOperationSubstitutionWitness_iff _).mpr ⟨i,rfl,?_⟩⟩
  simpa only [internalGodelUnaryOperationSubstitution_eq_fixed,internalSetGuardedEliminationAt] using h

theorem internalGodelUnaryOperationSubstitution_eq_iff_hf_bounded_certificate {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (y : V) :
    y = internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,o,internalSetGuardedEliminationSeed s X n t,p,d,W] boundedInternalGodelUnaryOperationSubstitutionWitness := by
  constructor
  · rintro rfl
    exact internalGodelUnaryOperationSubstitution_complete ho hn ht hTail hpHF hd hp
  · rintro ⟨W,_hW,h⟩
    exact (boundedInternalGodelUnaryOperationSubstitutionWitness_sound h).2.2.2

/-- The depth-zero compiler removes exactly the distinguished free hole.
Ordinary free names are unchanged; only operation argument bound variables lift. -/
theorem internalGodelUnaryOperationSubstitution_eliminates {o s X n t p : V}
    (ho : o ∈ (5 : V)) (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) :
    IsInternalSetOperationElimination
      (fun w ↦ internalGodelUnaryValue o (w ‘ 0))
      s X n t p (internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) 0 p) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ internalGodelUnaryValue (i.val : V) (w ‘ 0)) :=
    Language.DefinableFunction₂.comp (.const (i.val : V)) (by definability)
  rw [internalGodelUnaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_eliminates (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i) hp ht

/-- Existential closure only of the finite history support, not of a syntax
program or a semantic choice of formula. Parameters y,opcode,seed,source,depth. -/
def internalGodelUnaryOperationSubstitutionVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ (boundedInternalGodelUnaryOperationSubstitutionWitness.subst ![#1,#2,#3,#4,#5,#0])

theorem evalInSet_internalGodelUnaryOperationSubstitutionVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelUnaryOperationSubstitutionVerifier →
      e 1 ∈ (5 : V) ∧ e 3 ∈ cumulativeHierarchy (ω : V) ∧ e 4 ∈ (ω : V) ∧
        e 0 = internalGodelUnaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  intro h
  simp only [internalGodelUnaryOperationSubstitutionVerifier,evalInSet_exs_iff] at h
  obtain ⟨W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hActual := ((boundedInternalGodelUnaryOperationSubstitutionWitness_membershipBounded.subst _).evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
      Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) =
      ![e 0,e 1,e 2,e 3,e 4,W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalGodelUnaryOperationSubstitutionWitness_sound hActual

theorem evalInSet_internalGodelUnaryOperationSubstitutionVerifier_of_hf_subset {M s X n t : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (ho : e 1 ∈ (5 : V))
    (hSeed : e 2 = internalSetGuardedEliminationSeed s X n t)
    (hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hTail : kpair.π₂ (e 2) ∈ cumulativeHierarchy (ω : V))
    (hpHF : e 3 ∈ cumulativeHierarchy (ω : V)) (hd : e 4 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 2) (e 4)) (e 3)) :
    evalInSet M e Empty.elim internalGodelUnaryOperationSubstitutionVerifier ↔
      e 0 = internalGodelUnaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  constructor
  · intro h
    exact (evalInSet_internalGodelUnaryOperationSubstitutionVerifier_sound hM e he h).2.2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e 4)) (e 3) :=
      hSeed ▸ hp
    obtain ⟨W,hW,hAccept⟩ := (internalGodelUnaryOperationSubstitution_eq_iff_hf_bounded_certificate
      ho hn ht hTail' hpHF hd hp' (e 0)).mp (hSeed ▸ hy)
    rw [← hSeed] at hAccept
    have hActual : V ⊧/(W :> e) (boundedInternalGodelUnaryOperationSubstitutionWitness.subst ![#1,#2,#3,#4,#5,#0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
          Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) =
          ![e 0,e 1,e 2,e 3,e 4,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalGodelUnaryOperationSubstitutionVerifier,evalInSet_exs_iff]
    refine ⟨W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact ((boundedInternalGodelUnaryOperationSubstitutionWitness_membershipBounded.subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

end LO.FirstOrder.SetTheory
