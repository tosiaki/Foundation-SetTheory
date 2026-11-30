module

public import Foundation.FirstOrder.SetTheory.InternalSetTarskiFragmentComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflectionSentence
public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicFamilyWitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- Put a pure set formula into the expanded language without changing
its interpretation in an expansion of the specified membership structure. -/
def expandedPureSetFormula (E : ℕ → Type) {n : ℕ} (p : Semisentence ℒₛₑₜ n) : Semisentence L[E] n :=
  p.lMap (Language.toSetWithRelations E)

instance expandedPureSetFormula.defined {M : Type*} [Nonempty M] [SetStructure M] [s : Structure L[E] M]
    [hr : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M)] {n : ℕ}
    {p : Semisentence ℒₛₑₜ n} {P : (Fin n → M) → Prop} [Defined P p] :
    Defined P (expandedPureSetFormula E p) :=
  ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hr.out]; exact Defined.eval_iff (M := M) (φ := p) e)⟩

def nativeBinaryRelationTagFormula : Semisentence ℒₛₑₜ 1 :=
  f“r. r ∈ !((SetCodeExpr.nat 2).name)”

instance nativeBinaryRelationTagFormula.defined {M : Type*} [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭] :
    ℒₛₑₜ-predicate[M] (fun r ↦ r ∈ (2 : M)) via nativeBinaryRelationTagFormula :=
  ⟨fun e ↦ by simp [nativeBinaryRelationTagFormula]⟩

/-- The compositional laws of a candidate on D. The two quantified clauses
range over all of L, including witnesses outside the comparing set. -/
def expandedNativeFragmentClauses (R : Semisentence L[E] 2) : Semisentence L[E] 5 :=
  let tag := expandedPureSetFormula E nativeBinaryRelationTagFormula
  let term := expandedPureSetFormula E IsInternalSetTerm.dfn
  let form := expandedPureSetFormula E IsInternalSetFormula.dfn
  let rel := expandedPureSetFormula E internalSetRel.dfn
  let nrel := expandedPureSetFormula E internalSetNRel.dfn
  let atom := expandedPureSetFormula E InternalSetAtomicTruth.dfn
  let top := expandedPureSetFormula E internalSetVerum.dfn
  let bot := expandedPureSetFormula E internalSetFalsum.dfn
  let conj := expandedPureSetFormula E internalSetAnd.dfn
  let disj := expandedPureSetFormula E internalSetOr.dfn
  let all := expandedPureSetFormula E internalSetAll.dfn
  let exs := expandedPureSetFormula E internalSetExs.dfn
  let suc := expandedPureSetFormula E succ.dfn
  let pre := expandedPureSetFormula E internalSetIntrinsicPrepend.dfn
  let C := expandedPureSetFormula E isConstructibleFormula
  “D X e n v.
    (∀ r, !tag r → ∀ t u, !term X n t → !term X n u → ∀ a, !rel a r t u → a ∈ D →
      (!R v a ↔ !atom e v r t u)) ∧
    (∀ r, !tag r → ∀ t u, !term X n t → !term X n u → ∀ a, !nrel a r t u → a ∈ D →
      (!R v a ↔ ¬ !atom e v r t u)) ∧
    (∀ a, !top a → a ∈ D → !R v a) ∧ (∀ a, !bot a → a ∈ D → ¬ !R v a) ∧
    (∀ p q, !form X n p → !form X n q → ∀ a, !conj a p q → a ∈ D → (!R v a ↔ !R v p ∧ !R v q)) ∧
    (∀ p q, !form X n p → !form X n q → ∀ a, !disj a p q → a ∈ D → (!R v a ↔ !R v p ∨ !R v q)) ∧
    (∀ p k, !suc k n → !form X k p → ∀ a, !all a p → a ∈ D →
      (!R v a ↔ ∀ w z, !C w → !pre z w v → !R z p)) ∧
    (∀ p k, !suc k n → !form X k p → ∀ a, !exs a p → a ∈ D →
      (!R v a ↔ ∃ w z, !C w ∧ !pre z w v ∧ !R z p))”

theorem defined_expandedNativeFragmentClauses {M : Type*} [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙]
    [s : Structure L[E] M] [Structure.Eq L[E] M] [Structure.Mem L[E] M]
    (hr : s.lMap (Language.toSetWithRelations E) = standardStructure M)
    (φ : Semisentence L[E] 2) (R : M → M → Prop) [L[E]-relation[M] R via φ] :
    Defined (fun e : Fin 5 → M ↦ NativeFragmentClausesAt IsConstructible R (e 0) (e 1) (e 2) (e 3) (e 4))
      (expandedNativeFragmentClauses φ) := by
  letI : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hr⟩
  letI : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula :=
    ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  refine ⟨fun e ↦ ?_⟩
  simp [expandedNativeFragmentClauses]
  constructor
  · rintro ⟨hr,hn,ht,hf,ha,ho,hA,hE⟩
    exact ⟨by simpa using hr,by simpa using hn,ht,hf,ha,ho,hA,hE⟩
  · intro h
    exact ⟨by simpa using h.rel,by simpa using h.nrel,h.verum,h.falsum,h.conj,h.disj,h.all,h.exs⟩

end LO.FirstOrder.SetTheory
