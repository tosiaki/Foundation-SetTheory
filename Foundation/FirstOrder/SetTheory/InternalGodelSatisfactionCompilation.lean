module

public import Foundation.FirstOrder.SetTheory.InternalGodelTupleExpressions
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Fixed atomic sieve templates are instantiated at native coordinate
programs. No native formula is decoded into external formula syntax. -/
noncomputable def internalGodelSatAtomTemplate (r : Language.Set.Rel 2) (n i j : V) : V :=
  (godelAtomicSieveExpr (V := V) r).internalCode
    ![internalGodelTupleProductExpr n,internalGodelCoordinateExpr n i,internalGodelCoordinateExpr n j]

instance internalGodelSatAtomTemplate.definable (r : Language.Set.Rel 2) :
    ℒₛₑₜ-function₃[V] (internalGodelSatAtomTemplate r) := by
  have hP : Language.DefinableFunction ℒₛₑₜ
      (fun e : Fin 3 → V ↦ internalGodelTupleProductExpr (e 0)) := by definability
  have hI : Language.DefinableFunction ℒₛₑₜ
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 1)) := by definability
  have hJ : Language.DefinableFunction ℒₛₑₜ
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 2)) := by definability
  have h := (godelAtomicSieveExpr (V := V) r).internalCode_function_definable
    ![(fun e : Fin 3 → V ↦ internalGodelTupleProductExpr (e 0)),
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 1)),
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 2))]
    (Fin.cases hP (Fin.cases hI (Fin.cases hJ (fun k ↦ Fin.elim0 k))))
  convert h using 1
  funext e
  apply congrArg (godelAtomicSieveExpr (V := V) r).internalCode
  funext k
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l ↦ Fin.elim0 l))) k

noncomputable def internalGodelSatAtom (n r i j : V) : V := by
  classical
  exact if r = 0 then internalGodelSatAtomTemplate .eq n i j
    else internalGodelSatAtomTemplate .mem n i j

instance internalGodelSatAtom.definable : ℒₛₑₜ-function₄[V] internalGodelSatAtom := by
  have hd : ℒₛₑₜ-relation₅[V] (fun z n r i j ↦
      (r = 0 ∧ z = internalGodelSatAtomTemplate .eq n i j) ∨
      (r ≠ 0 ∧ z = internalGodelSatAtomTemplate .mem n i j)) := by definability
  apply hd.of_iff
  intro e
  change e 0 = internalGodelSatAtom (e 1) (e 2) (e 3) (e 4) ↔ _
  unfold internalGodelSatAtom
  split_ifs <;> simp_all

noncomputable def internalGodelSatAtomAt (n p : V) : V :=
  internalGodelSatAtom n (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
    (kpair.π₂ (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
    (kpair.π₂ (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))))

instance internalGodelSatAtomAt.definable : ℒₛₑₜ-function₂[V] internalGodelSatAtomAt := by
  unfold internalGodelSatAtomAt
  exact Language.DefinableFunction₄.comp (F := internalGodelSatAtom)
    (Language.DefinableFunction.projection 0) (by definability) (by definability) (by definability)

/-- A native empty-result program, not a constant or oracle node. -/
noncomputable def internalGodelSatFalseExpr : V :=
  internalGodelBinary 3 (internalGodelVar 0) (internalGodelVar 0)

instance internalGodelSatFalseExpr.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalGodelSatFalseExpr : V) := by
  unfold internalGodelSatFalseExpr
  definability

/-- Binary union expressed by doubleton followed by union. -/
noncomputable def internalGodelSatUnion (p q : V) : V :=
  internalGodelUnary 0 (internalGodelBinary 0 p q)

instance internalGodelSatUnion.definable : ℒₛₑₜ-function₂[V] internalGodelSatUnion := by
  unfold internalGodelSatUnion
  definability

/-- Local program compilation at one native arity. Child-history values
are graphs over all native arities, so quantifiers read the successor
arity without changing the rank-recursion measure. Invalid root tags
have an explicit ten-operation empty-result default. -/
noncomputable def internalGodelSatCompileAt (n p h : V) : V := by
  classical
  exact if kpair.π₁ p = 0 then internalGodelSatAtomAt n p
    else if kpair.π₁ p = 1 then internalGodelBinary 3 (internalGodelTupleProductExpr n)
      (internalGodelSatAtomAt n p)
    else if kpair.π₁ p = 2 then internalGodelTupleProductExpr n
    else if kpair.π₁ p = 3 then internalGodelSatFalseExpr
    else if kpair.π₁ p = 4 then internalGodelBinary 4
      ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)
    else if kpair.π₁ p = 5 then internalGodelSatUnion
      ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)
    else if kpair.π₁ p = 6 then internalGodelBinary 3 (internalGodelTupleProductExpr n)
      (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
        ((h ‘ (kpair.π₂ p)) ‘ (succ n))))
    else if kpair.π₁ p = 7 then internalGodelUnary 1 ((h ‘ (kpair.π₂ p)) ‘ (succ n))
    else internalGodelSatFalseExpr

instance internalGodelSatCompileAt.definable : ℒₛₑₜ-function₃[V] internalGodelSatCompileAt := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z n p h ↦
      (kpair.π₁ p = 0 ∧ z = internalGodelSatAtomAt n p) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p = 1 ∧ z =
        internalGodelBinary 3 (internalGodelTupleProductExpr n) (internalGodelSatAtomAt n p)) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p = 2 ∧ z = internalGodelTupleProductExpr n) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p = 3 ∧
        z = internalGodelSatFalseExpr) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p = 4 ∧ z = internalGodelBinary 4
          ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p = 5 ∧ z = internalGodelSatUnion
          ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p ≠ 5 ∧ kpair.π₁ p = 6 ∧ z =
          internalGodelBinary 3 (internalGodelTupleProductExpr n)
            (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
              ((h ‘ (kpair.π₂ p)) ‘ (succ n))))) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p ≠ 5 ∧ kpair.π₁ p ≠ 6 ∧ kpair.π₁ p = 7 ∧ z =
          internalGodelUnary 1 ((h ‘ (kpair.π₂ p)) ‘ (succ n))) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p ≠ 5 ∧ kpair.π₁ p ≠ 6 ∧ kpair.π₁ p ≠ 7 ∧
          z = internalGodelSatFalseExpr)) := by
    apply Language.Definable.or
    · definability
    apply Language.Definable.or
    · definability
    apply Language.Definable.or
    · definability
    apply Language.Definable.or
    · definability
    apply Language.Definable.or
    · definability
    apply Language.Definable.or
    · definability
    apply Language.Definable.or
    · definability
    apply Language.Definable.or <;> definability
  apply hd.of_iff
  intro e
  change e 0 = internalGodelSatCompileAt (e 1) (e 2) (e 3) ↔ _
  unfold internalGodelSatCompileAt
  split_ifs <;> simp_all

/-- Replacement assembles a graph of programs at every native arity.
The recursive history is still indexed only by lower-rank formula codes. -/
noncomputable def internalGodelSatStep (p h : V) : V :=
  classFunctionRestriction (fun n ↦ internalGodelSatCompileAt n p h) (by definability) (ω : V)

instance internalGodelSatStep.definable : ℒₛₑₜ-function₂[V] internalGodelSatStep := by
  have hd : ℒₛₑₜ-relation₃[V] (fun f p h ↦ ∀ q,
      q ∈ f ↔ ∃ n ∈ (ω : V), q = ⟨n,internalGodelSatCompileAt n p h⟩ₖ) := by definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalGodelSatStep,mem_classFunctionRestriction]
  rfl

theorem internalGodelSatStep_value {n : V} (hn : n ∈ (ω : V)) (p h : V) :
    (internalGodelSatStep p h) ‘ n = internalGodelSatCompileAt n p h := by
  change (classFunctionRestriction (fun n ↦ internalGodelSatCompileAt n p h)
    (by definability) (ω : V)) ‘ n = _
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hn,rfl⟩)

/-- One native rank recursion produces the entire arity family. -/
noncomputable def internalGodelSatFamily (p : V) : V :=
  rankRecursion internalGodelSatStep (by definability) p

instance internalGodelSatFamily.definable : ℒₛₑₜ-function₁[V] internalGodelSatFamily :=
  rankRecursion.definable _ _

noncomputable def internalGodelSatExpr (n p : V) : V := (internalGodelSatFamily p) ‘ n

instance internalGodelSatExpr.definable : ℒₛₑₜ-function₂[V] internalGodelSatExpr := by
  unfold internalGodelSatExpr
  definability

noncomputable def internalGodelSatHistory (p : V) : V :=
  classFunctionRestriction internalGodelSatFamily (by definability) (cumulativeHierarchy (rank p))

theorem internalGodelSatExpr_eq {n : V} (hn : n ∈ (ω : V)) (p : V) :
    internalGodelSatExpr n p = internalGodelSatCompileAt n p (internalGodelSatHistory p) := by
  unfold internalGodelSatExpr internalGodelSatFamily
  rw [rankRecursion_eq,internalGodelSatStep_value hn]
  rfl

theorem internalGodelSatHistory_value {p q : V} (h : rank q ∈ rank p) :
    (internalGodelSatHistory p) ‘ q = internalGodelSatFamily q :=
  rankRecursion_history_value internalGodelSatStep (by definability) h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_ne (i j : ℕ) (h : i ≠ j) : (i : V) ≠ (j : V) :=
  (SetSyntaxQuotation.natCode_eq_iff i j).not.mpr h

theorem internalGodelSatExpr_rel {n : V} (hn : n ∈ (ω : V)) (r i j : V) :
    internalGodelSatExpr n (internalSetRel r (internalSetBvar i) (internalSetBvar j)) =
      internalGodelSatAtom n r i j := by
  rw [internalGodelSatExpr_eq hn]
  simp only [internalGodelSatCompileAt,internalGodelSatAtomAt,internalSetRel,internalSetBvar,
    kpair.π₁_kpair,kpair.π₂_kpair,if_true]

theorem internalGodelSatExpr_nrel {n : V} (hn : n ∈ (ω : V)) (r i j : V) :
    internalGodelSatExpr n (internalSetNRel r (internalSetBvar i) (internalSetBvar j)) =
      internalGodelBinary 3 (internalGodelTupleProductExpr n) (internalGodelSatAtom n r i j) := by
  rw [internalGodelSatExpr_eq hn]
  simp only [internalGodelSatCompileAt,internalGodelSatAtomAt,internalSetNRel,internalSetBvar,
    kpair.π₁_kpair,kpair.π₂_kpair,one_ne_zero,if_false,if_true]

theorem internalGodelSatExpr_verum {n : V} (hn : n ∈ (ω : V)) :
    internalGodelSatExpr n (internalSetVerum : V) = internalGodelTupleProductExpr n := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetVerum : V) = (2 : V) from kpair.π₁_kpair _ _]
  have h0 : (2 : V) ≠ 0 := tag_ne 2 0 (by decide)
  have h1 : (2 : V) ≠ 1 := tag_ne 2 1 (by decide)
  simp only [h0,h1,if_false,if_true]

theorem internalGodelSatExpr_falsum {n : V} (hn : n ∈ (ω : V)) :
    internalGodelSatExpr n (internalSetFalsum : V) = internalGodelSatFalseExpr := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetFalsum : V) = (3 : V) from kpair.π₁_kpair _ _]
  have h0 : (3 : V) ≠ 0 := tag_ne 3 0 (by decide)
  have h1 : (3 : V) ≠ 1 := tag_ne 3 1 (by decide)
  have h2 : (3 : V) ≠ 2 := tag_ne 3 2 (by decide)
  simp only [h0,h1,h2,if_false,if_true]

theorem internalGodelSatExpr_and {n : V} (hn : n ∈ (ω : V)) (p q : V) :
    internalGodelSatExpr n (internalSetAnd p q) =
      internalGodelBinary 4 (internalGodelSatExpr n p) (internalGodelSatExpr n q) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetAnd p q) = (4 : V) from kpair.π₁_kpair _ _]
  have h0 : (4 : V) ≠ 0 := tag_ne 4 0 (by decide)
  have h1 : (4 : V) ≠ 1 := tag_ne 4 1 (by decide)
  have h2 : (4 : V) ≠ 2 := tag_ne 4 2 (by decide)
  have h3 : (4 : V) ≠ 3 := tag_ne 4 3 (by decide)
  simp only [h0,h1,h2,h3,if_false,if_true]
  rw [show kpair.π₂ (internalSetAnd p q) = ⟨p,q⟩ₖ from kpair.π₂_kpair _ _]
  simp only [kpair.π₁_kpair,kpair.π₂_kpair]
  change internalGodelBinary 4 (((internalGodelSatHistory (internalSetAnd p q)) ‘ p) ‘ n)
    (((internalGodelSatHistory (internalSetAnd p q)) ‘ q) ‘ n) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetAnd_left p q),
    internalGodelSatHistory_value (rank_lt_internalSetAnd_right p q)]
  rfl

theorem internalGodelSatExpr_or {n : V} (hn : n ∈ (ω : V)) (p q : V) :
    internalGodelSatExpr n (internalSetOr p q) =
      internalGodelSatUnion (internalGodelSatExpr n p) (internalGodelSatExpr n q) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetOr p q) = (5 : V) from kpair.π₁_kpair _ _]
  have h0 : (5 : V) ≠ 0 := tag_ne 5 0 (by decide)
  have h1 : (5 : V) ≠ 1 := tag_ne 5 1 (by decide)
  have h2 : (5 : V) ≠ 2 := tag_ne 5 2 (by decide)
  have h3 : (5 : V) ≠ 3 := tag_ne 5 3 (by decide)
  have h4 : (5 : V) ≠ 4 := tag_ne 5 4 (by decide)
  simp only [h0,h1,h2,h3,h4,if_false,if_true]
  rw [show kpair.π₂ (internalSetOr p q) = ⟨p,q⟩ₖ from kpair.π₂_kpair _ _]
  simp only [kpair.π₁_kpair,kpair.π₂_kpair]
  change internalGodelSatUnion (((internalGodelSatHistory (internalSetOr p q)) ‘ p) ‘ n)
    (((internalGodelSatHistory (internalSetOr p q)) ‘ q) ‘ n) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetOr_left p q),
    internalGodelSatHistory_value (rank_lt_internalSetOr_right p q)]
  rfl

theorem internalGodelSatExpr_all {n : V} (hn : n ∈ (ω : V)) (p : V) :
    internalGodelSatExpr n (internalSetAll p) =
      internalGodelBinary 3 (internalGodelTupleProductExpr n)
        (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
          (internalGodelSatExpr (succ n) p))) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetAll p) = (6 : V) from kpair.π₁_kpair _ _]
  have h0 : (6 : V) ≠ 0 := tag_ne 6 0 (by decide)
  have h1 : (6 : V) ≠ 1 := tag_ne 6 1 (by decide)
  have h2 : (6 : V) ≠ 2 := tag_ne 6 2 (by decide)
  have h3 : (6 : V) ≠ 3 := tag_ne 6 3 (by decide)
  have h4 : (6 : V) ≠ 4 := tag_ne 6 4 (by decide)
  have h5 : (6 : V) ≠ 5 := tag_ne 6 5 (by decide)
  simp only [h0,h1,h2,h3,h4,h5,if_false,if_true]
  rw [show kpair.π₂ (internalSetAll p) = p from kpair.π₂_kpair _ _]
  change internalGodelBinary 3 (internalGodelTupleProductExpr n)
    (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
      (((internalGodelSatHistory (internalSetAll p)) ‘ p) ‘ (succ n)))) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetAll p)]
  rfl

theorem internalGodelSatExpr_exs {n : V} (hn : n ∈ (ω : V)) (p : V) :
    internalGodelSatExpr n (internalSetExs p) =
      internalGodelUnary 1 (internalGodelSatExpr (succ n) p) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetExs p) = (7 : V) from kpair.π₁_kpair _ _]
  have h0 : (7 : V) ≠ 0 := tag_ne 7 0 (by decide)
  have h1 : (7 : V) ≠ 1 := tag_ne 7 1 (by decide)
  have h2 : (7 : V) ≠ 2 := tag_ne 7 2 (by decide)
  have h3 : (7 : V) ≠ 3 := tag_ne 7 3 (by decide)
  have h4 : (7 : V) ≠ 4 := tag_ne 7 4 (by decide)
  have h5 : (7 : V) ≠ 5 := tag_ne 7 5 (by decide)
  have h6 : (7 : V) ≠ 6 := tag_ne 7 6 (by decide)
  simp only [h0,h1,h2,h3,h4,h5,h6,if_false,if_true]
  rw [show kpair.π₂ (internalSetExs p) = p from kpair.π₂_kpair _ _]
  change internalGodelUnary 1 (((internalGodelSatHistory (internalSetExs p)) ‘ p) ‘ (succ n)) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetExs p)]
  rfl

end LO.FirstOrder.SetTheory
