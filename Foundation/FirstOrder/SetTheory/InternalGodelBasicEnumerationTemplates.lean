module

public import Foundation.FirstOrder.SetTheory.InternalGodelBasicPresentations
public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem map_term {X n k t i : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hi : i ∈ k) :
    IsInternalSetTerm X n (t ‘ i) :=
  mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht hi))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem zero_term {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

/-- A deterministic doubleton element enumerator. The native body is
substituted twice into a fixed syntactic expression, never selected from
an existential semantic specification. -/
noncomputable def internalGodelDoubletonEnumeration (X n t p : V) : V :=
  internalSetOr (internalSetBoundedInstantiateBody X n (t ‘ (0 : V)) p)
    (internalSetBoundedInstantiateBody X n (t ‘ (1 : V)) p)

instance internalGodelDoubletonEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelDoubletonEnumeration := by
  letI : ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody :=
    internalSetBoundedInstantiateBody_function_definable
  exact Language.DefinableFunction₂.comp (F := internalSetOr)
    (Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
      (.projection 3))
    (Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V)))
      (.projection 3))

private theorem internalGodelDoubletonEnumeration_spec {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDoubletonEnumeration X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelDoubletonEnumeration X n t p) ↔
          ∃ a ∈ M, a ∈ doubleton ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelDoubletonEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (2 : V))
  have ht1 := map_term ht (by simp : (1 : V) ∈ (2 : V))
  have hq0 := internalSetBoundedInstantiateBody_bounded ht0 hp
  have hq1 := internalSetBoundedInstantiateBody_bounded ht1 hp
  refine ⟨hq0.or hq1,?_⟩
  intro M ε v _hM hε hv
  rw [internalSetEval_or hv hq0.formula hq1.formula,
    internalSetEval_boundedInstantiateBody ht0 hp.formula hε hv,
    internalSetEval_boundedInstantiateBody ht1 hp.formula hε hv,
    internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
    internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨_,ht0.value_mem hε hv,mem_doubleton_iff.mpr (.inl rfl),h⟩
    · exact ⟨_,ht1.value_mem hε hv,mem_doubleton_iff.mpr (.inr rfl),h⟩
  · rintro ⟨a,_ha,ha,hp⟩
    rcases mem_doubleton_iff.mp ha with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp

theorem internalGodelDoubletonEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDoubletonEnumeration X n t p) :=
  (internalGodelDoubletonEnumeration_spec ht hp).1

theorem eval_internalGodelDoubletonEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDoubletonEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ doubleton ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelDoubletonEnumeration_spec ht hp).2 M ε v hM hε hv

/-- One common deterministic clipping template: true is intersection,
false is difference. The membership polarity is a fixed syntactic choice. -/
noncomputable def internalGodelSubsetEnumeration (positive : Bool) (_X _n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V)) (internalSetAnd p
    (if positive then
      internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
    else
      internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))))

instance internalGodelSubsetEnumeration.definable (positive : Bool) :
    ℒₛₑₜ-function₄[V] (internalGodelSubsetEnumeration positive) := by
  cases positive
  · exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
      (Language.DefinableFunction₂.comp (F := internalSetAnd) (.projection 3)
        (Language.DefinableFunction₃.comp (F := internalSetNRel)
          (.const (1 : V)) (.const (internalSetBvar (0 : V)))
          (Language.DefinableFunction₁.comp (F := internalSetTermShift)
            (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V))))))
  · exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
      (Language.DefinableFunction₂.comp (F := internalSetAnd) (.projection 3)
        (Language.DefinableFunction₃.comp (F := internalSetRel)
          (.const (1 : V)) (.const (internalSetBvar (0 : V)))
          (Language.DefinableFunction₁.comp (F := internalSetTermShift)
            (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V))))))

private theorem internalGodelSubsetEnumeration_spec (positive : Bool) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSubsetEnumeration positive X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelSubsetEnumeration positive X n t p) ↔
          ∃ a ∈ M, a ∈ (if positive then ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∩ ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))
          else ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) \ ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelSubsetEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (2 : V))
  have ht1 := map_term ht (by simp : (1 : V) ∈ (2 : V))
  have hz := zero_term (X := X) ht0.1
  let test := if positive then
    internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
    else internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
  have hTest : IsInternalBoundedFormula X (succ n) test := by
    cases positive
    · exact .nrel (by simp) hz ht1.shift
    · exact .rel (by simp) hz ht1.shift
  refine ⟨(hp.and hTest).bex ht0,?_⟩
  intro M ε v _hM hε hv
  have heTest (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v) test ↔
        if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
          else a ∉ internalSetTermValue ε v (t ‘ (1 : V)) := by
    cases positive
    · rw [show test = internalSetNRel (1 : V) (internalSetBvar (0 : V))
          (internalSetTermShift (t ‘ (1 : V))) from rfl,
        internalSetEval_nrel (hv.prepend ha) (by simp) hz ht1.shift,
        internalSetAtomicTruth_mem,internalSetTermValue_bvar,
        assignmentPrepend_zero hv ha,internalSetTermValue_shift ht1 hv ha]
      rfl
    · rw [show test = internalSetRel (1 : V) (internalSetBvar (0 : V))
          (internalSetTermShift (t ‘ (1 : V))) from rfl,
        internalSetEval_rel (hv.prepend ha) (by simp) hz ht1.shift,
        internalSetAtomicTruth_mem,internalSetTermValue_bvar,
        assignmentPrepend_zero hv ha,internalSetTermValue_shift ht1 hv ha]
      rfl
  rw [internalSetEval_membershipBex hv ht0 (hp.and hTest).formula,
    internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
    internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
  have hAnd (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v) (internalSetAnd p test) ↔
        InternalSetEval M X ε (assignmentPrepend M n a v) p ∧
          (if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
            else a ∉ internalSetTermValue ε v (t ‘ (1 : V))) :=
    (internalSetEval_and (hv.prepend ha) hp.formula hTest.formula).trans
      (and_congr Iff.rfl (heTest a ha))
  constructor
  · rintro ⟨a,ha,h0,hAndA⟩
    obtain ⟨hpa,h1⟩ := (hAnd a ha).mp hAndA
    refine ⟨a,ha,?_,hpa⟩
    cases positive
    · exact mem_sdiff_iff.mpr ⟨h0,h1⟩
    · exact mem_inter_iff.mpr ⟨h0,h1⟩
  · rintro ⟨a,ha,hCut,hpa⟩
    have h01 : a ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
        (if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
          else a ∉ internalSetTermValue ε v (t ‘ (1 : V))) := by
      cases positive
      · exact mem_sdiff_iff.mp hCut
      · exact mem_inter_iff.mp hCut
    exact ⟨a,ha,h01.1,(hAnd a ha).mpr ⟨hpa,h01.2⟩⟩

theorem internalGodelSubsetEnumeration_bounded (positive : Bool) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSubsetEnumeration positive X n t p) :=
  (internalGodelSubsetEnumeration_spec positive ht hp).1

theorem eval_internalGodelSubsetEnumeration (positive : Bool) {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelSubsetEnumeration positive X n t p) ↔
      ∃ a ∈ M, a ∈ (if positive then ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∩ ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))
          else ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) \ ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelSubsetEnumeration_spec positive ht hp).2 M ε v hM hε hv

noncomputable def internalGodelDiffEnumeration (X n t p : V) : V :=
  internalGodelSubsetEnumeration false X n t p

instance internalGodelDiffEnumeration.definable : ℒₛₑₜ-function₄[V] internalGodelDiffEnumeration :=
  internalGodelSubsetEnumeration.definable false

theorem internalGodelDiffEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDiffEnumeration X n t p) :=
  internalGodelSubsetEnumeration_bounded false ht hp

theorem eval_internalGodelDiffEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDiffEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) \ ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  eval_internalGodelSubsetEnumeration false hM ht hp hε hv

noncomputable def internalGodelInterEnumeration (X n t p : V) : V :=
  internalGodelSubsetEnumeration true X n t p

instance internalGodelInterEnumeration.definable : ℒₛₑₜ-function₄[V] internalGodelInterEnumeration :=
  internalGodelSubsetEnumeration.definable true

theorem internalGodelInterEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelInterEnumeration X n t p) :=
  internalGodelSubsetEnumeration_bounded true ht hp

theorem eval_internalGodelInterEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelInterEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∩ ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  eval_internalGodelSubsetEnumeration true hM ht hp hε hv

/-- Enumerate a member of the input and then one of its elements.
The body lift is fixed, but its underlying native context is arbitrary. -/
noncomputable def internalGodelSUnionEnumeration (X n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetBoundedBodyLift 1 X n p))

instance internalGodelSUnionEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelSUnionEnumeration := by
  letI : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 1) :=
    internalSetBoundedBodyLift_function_definable 1
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (.const (internalSetBvar (0 : V)))
      (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1)
        (.projection 0) (.projection 1) (.projection 3)))

private theorem internalGodelSUnionEnumeration_spec {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSUnionEnumeration X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelSUnionEnumeration X n t p) ↔
          ∃ a ∈ M, a ∈ ⋃ˢ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelSUnionEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (1 : V))
  have hz := zero_term (X := X) ht0.1
  have hL := internalSetBoundedBodyLift_bounded ht0.1 hp 1
  have hInner := hL.bex hz
  refine ⟨hInner.bex ht0,?_⟩
  intro M ε v hM hε hv
  have heBody (u a : V) (hu : u ∈ M) (ha : a ∈ M) :
      InternalSetEval M X ε
        (assignmentPrepend M (succ n) a (assignmentPrepend M n u v))
        (internalSetBoundedBodyLift 1 X n p) ↔
        InternalSetEval M X ε (assignmentPrepend M n a v) p := by
    exact internalSetEval_boundedBodyLift (k := 1) (w := ![u]) hp.formula hε hv ha
      (Fin.cases hu (fun j ↦ Fin.elim0 j))
  have hExpand :
      InternalSetEval M X ε v (internalSetMembershipBex (t ‘ (0 : V))
        (internalSetMembershipBex (internalSetBvar (0 : V))
          (internalSetBoundedBodyLift 1 X n p))) ↔
        ∃ u ∈ M, u ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          ∃ a ∈ M, a ∈ u ∧
            InternalSetEval M X ε (assignmentPrepend M n a v) p := by
    rw [internalSetEval_membershipBex hv ht0 hInner.formula]
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro _huT
    rw [internalSetEval_membershipBex (hv.prepend hu) hz hL.formula,
      internalSetTermValue_bvar,assignmentPrepend_zero hv hu]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    exact and_congr Iff.rfl (heBody u a hu ha)
  rw [hExpand,internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
  constructor
  · rintro ⟨u,_hu,huT,a,ha,hau,hpa⟩
    exact ⟨a,ha,mem_sUnion_iff.mpr ⟨u,huT,hau⟩,hpa⟩
  · rintro ⟨a,ha,haU,hpa⟩
    obtain ⟨u,huT,hau⟩ := mem_sUnion_iff.mp haU
    exact ⟨u,hM.transitive _ (ht0.value_mem hε hv) _ huT,huT,a,ha,hau,hpa⟩

theorem internalGodelSUnionEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSUnionEnumeration X n t p) :=
  (internalGodelSUnionEnumeration_spec ht hp).1

theorem eval_internalGodelSUnionEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelSUnionEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ ⋃ˢ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelSUnionEnumeration_spec ht hp).2 M ε v hM hε hv

/-- The sole fixed external predicate used by the domain template.
All arguments inserted into it are actual native terms. -/
noncomputable def internalGodelDomainEnumerationTest (X n z R : V) : V :=
  internalSetBoundedInstantiateFormula X n
    (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1) ![z,R]

instance internalGodelDomainEnumerationTest.definable :
    ℒₛₑₜ-function₄[V] internalGodelDomainEnumerationTest :=
  internalSetBoundedInstantiateFormula_function_definable
    (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)
    (fun w : Fin 4 → V ↦ w 0) (fun w ↦ w 1)
    ![(fun w ↦ w 2),(fun w ↦ w 3)]
    (.projection 0) (.projection 1)
    (Fin.cases (.projection 2) (Fin.cases (.projection 3) (fun i ↦ Fin.elim0 i)))

theorem internalGodelDomainEnumerationTest_bounded {X n z R : V}
    (hz : IsInternalSetTerm X n z) (hR : IsInternalSetTerm X n R) :
    IsInternalBoundedFormula X n (internalGodelDomainEnumerationTest X n z R) :=
  internalSetBoundedInstantiateFormula_bounded
    (boundedDomainMemGraph_membershipBounded _ _) hz.1
    (Fin.cases hz (Fin.cases hR (fun i ↦ Fin.elim0 i)))

theorem internalGodelDomainEnumerationTest_eval {M X n ε v z R : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hR : IsInternalSetTerm X n R) (hε : ε ∈ M ^ X)
    (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDomainEnumerationTest X n z R) ↔
      internalSetTermValue ε v z ∈ domain (internalSetTermValue ε v R) := by
  rw [internalGodelDomainEnumerationTest,internalSetEval_boundedInstantiateFormula hM
    (boundedDomainMemGraph_membershipBounded _ _)
    (Fin.cases hz (Fin.cases hR (fun i ↦ Fin.elim0 i))) hε hv,
    eval_boundedDomainMemGraph_iff]
  rfl

/-- A domain value is enumerated inside an actual input row, then
checked by the fixed domain predicate. No new operation value or
semantic-correctness witness is chosen. -/
noncomputable def internalGodelDomainEnumeration (X n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetBvar (0 : V))
        (internalSetAnd
          (internalGodelDomainEnumerationTest X (internalSetNativeContext 3 n)
            (internalSetBvar (0 : V)) (internalSetNativeTermLift 3 (t ‘ (0 : V))))
          (internalSetBoundedBodyLift 2 X n p))))

instance internalGodelDomainEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelDomainEnumeration := by
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext 3) :=
    internalSetNativeContext_function_definable 3
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeTermLift 3) :=
    internalSetNativeTermLift_function_definable 3
  letI : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 2) :=
    internalSetBoundedBodyLift_function_definable 2
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (.const (internalSetBvar (0 : V)))
      (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
        (.const (internalSetBvar (0 : V)))
        (Language.DefinableFunction₂.comp (F := internalSetAnd)
          (Language.DefinableFunction₄.comp (F := internalGodelDomainEnumerationTest)
            (.projection 0)
            (Language.DefinableFunction₁.comp (F := internalSetNativeContext 3) (.projection 1))
            (.const (internalSetBvar (0 : V)))
            (Language.DefinableFunction₁.comp (F := internalSetNativeTermLift 3)
              (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))))
          (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2)
            (.projection 0) (.projection 1) (.projection 3)))))

private theorem internalGodelDomainEnumeration_spec {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDomainEnumeration X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelDomainEnumeration X n t p) ↔
          ∃ a ∈ M, a ∈ domain ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelDomainEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (1 : V))
  have h0 := zero_term (X := X) ht0.1
  have h1 := zero_term (X := X) (ω_succ_closed ht0.1)
  have h2 := zero_term (X := X) (ω_succ_closed (ω_succ_closed ht0.1))
  let g := internalGodelDomainEnumerationTest X (internalSetNativeContext 3 n)
    (internalSetBvar (0 : V)) (internalSetNativeTermLift 3 (t ‘ (0 : V)))
  have hg : IsInternalBoundedFormula X (internalSetNativeContext 3 n) g :=
    internalGodelDomainEnumerationTest_bounded h2 (ht0.nativeLift 3)
  have hL := internalSetBoundedBodyLift_bounded ht0.1 hp 2
  have hQ2 := (hg.and hL).bex h1
  have hQ1 := hQ2.bex h0
  let q := internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetBvar (0 : V))
        (internalSetAnd g (internalSetBoundedBodyLift 2 X n p))))
  refine ⟨hQ1.bex ht0,?_⟩
  intro M ε v hM hε hv
  have heGraph (r u a : V) (hr : r ∈ M) (hu : u ∈ M) (ha : a ∈ M) :
      InternalSetEval M X ε
        (assignmentPrepend M (succ (succ n)) a
          (assignmentPrepend M (succ n) u (assignmentPrepend M n r v))) g ↔
        a ∈ domain (internalSetTermValue ε v (t ‘ (0 : V))) := by
    have hW : ∀ i : Fin 3, (![a,u,r] : Fin 3 → V) i ∈ M :=
      Fin.cases ha (Fin.cases hu (Fin.cases hr (fun i ↦ Fin.elim0 i)))
    dsimp only [g,internalSetNativeContext]
    rw [internalGodelDomainEnumerationTest_eval hM h2 (ht0.nativeLift 3) hε
      (((hv.prepend hr).prepend hu).prepend ha),
      internalSetTermValue_bvar,assignmentPrepend_zero ((hv.prepend hr).prepend hu) ha]
    have hLift := internalSetTermValue_nativeLift (ε := ε) ht0 hv hW
    simp only [internalAssignmentPrefix,internalSetNativeContext,
      Matrix.cons_val_zero,Matrix.cons_val_succ] at hLift
    rw [hLift]
  have heBody (r u a : V) (hr : r ∈ M) (hu : u ∈ M) (ha : a ∈ M) :
      InternalSetEval M X ε
        (assignmentPrepend M (succ (succ n)) a
          (assignmentPrepend M (succ n) u (assignmentPrepend M n r v)))
        (internalSetBoundedBodyLift 2 X n p) ↔
        InternalSetEval M X ε (assignmentPrepend M n a v) p :=
    internalSetEval_boundedBodyLift (k := 2) (w := ![u,r]) hp.formula hε hv ha
      (Fin.cases hu (Fin.cases hr (fun i ↦ Fin.elim0 i)))
  have hExpand : InternalSetEval M X ε v q ↔
      ∃ r ∈ M, r ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
        ∃ u ∈ M, u ∈ r ∧ ∃ a ∈ M, a ∈ u ∧
          (a ∈ domain (internalSetTermValue ε v (t ‘ (0 : V))) ∧
            InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
    rw [internalSetEval_membershipBex hv ht0 hQ1.formula]
    apply exists_congr
    intro r
    apply and_congr_right
    intro hr
    apply and_congr_right
    intro _hrT
    rw [internalSetEval_membershipBex (hv.prepend hr) h0 hQ2.formula,
      internalSetTermValue_bvar,assignmentPrepend_zero hv hr]
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro _hur
    rw [internalSetEval_membershipBex ((hv.prepend hr).prepend hu) h1 (hg.and hL).formula,
      internalSetTermValue_bvar,assignmentPrepend_zero (hv.prepend hr) hu]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    apply and_congr_right
    intro _hau
    rw [internalSetEval_and (((hv.prepend hr).prepend hu).prepend ha) hg.formula hL.formula,
      heGraph r u a hr hu ha,heBody r u a hr hu ha]
  rw [hExpand,internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
  constructor
  · rintro ⟨_r,_hr,_hrT,_u,_hu,_hur,a,ha,_hau,hDom,hpa⟩
    exact ⟨a,ha,hDom,hpa⟩
  · rintro ⟨a,ha,hDom,hpa⟩
    obtain ⟨b,hab⟩ := mem_domain_iff.mp hDom
    have hrM := hM.transitive _ (ht0.value_mem hε hv) _ hab
    have huR : doubleton a b ∈ (⟨a,b⟩ₖ : V) := by
      simp [kpair,← pair_eq_doubleton]
    have huM := hM.transitive _ hrM _ huR
    exact ⟨⟨a,b⟩ₖ,hrM,hab,doubleton a b,huM,huR,a,ha,by simp,hDom,hpa⟩

theorem internalGodelDomainEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDomainEnumeration X n t p) :=
  (internalGodelDomainEnumeration_spec ht hp).1

theorem eval_internalGodelDomainEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDomainEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ domain ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelDomainEnumeration_spec ht hp).2 M ε v hM hε hv

end LO.FirstOrder.SetTheory

