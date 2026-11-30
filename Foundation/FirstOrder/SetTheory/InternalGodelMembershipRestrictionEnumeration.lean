module

public import Foundation.FirstOrder.SetTheory.InternalGodelRelationalEnumeratorCertificates
public import Foundation.FirstOrder.SetTheory.BoundedSetCodeExpr
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Product rows already present the components as [x,y]. Test x ∈ y
before compiling the ordinary pair output; no additional swap occurs. -/
noncomputable def internalGodelMembershipRestrictionEnumeration (X n t p : V) : V :=
  internalGodelProductRowsEnumeration X n t
    (internalSetAnd (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)))
      (internalSetComponentBody 2 internalGodelKPairBody X n p))

instance internalGodelMembershipRestrictionEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelMembershipRestrictionEnumeration := by
  unfold internalGodelMembershipRestrictionEnumeration
  exact Language.DefinableFunction₄.comp (F := internalGodelProductRowsEnumeration)
    (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₂.comp (F := internalSetAnd)
      (.const (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))))
      (Language.DefinableFunction₃.comp (F := internalSetComponentBody 2 internalGodelKPairBody)
        (.projection 0) (.projection 1) (.projection 3)))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem restriction_component_terms {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) ∧
      IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (1 : V)) := by
  have h (i : Fin 2) : IsInternalSetTerm X (internalSetNativeContext 2 n)
      (internalSetBvar (i.val : V)) := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn i⟩
  exact ⟨by simpa only [cast_zero_def] using h 0,
    by simpa only [cast_one_def] using h 1⟩

private theorem restriction_filter_bounded {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalBoundedFormula X (internalSetNativeContext 2 n)
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))) := by
  obtain ⟨h0,h1⟩ := restriction_component_terms (X := X) hn
  exact .rel (by simp : (1 : V) ∈ (2 : V)) h0 h1

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem restriction_closed_pair {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x,y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x,y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton,pair_eq_doubleton]
    rfl
  exact he ▸ h

private theorem restriction_component_eval {M X n p ε v x y : V}
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) (hx : x ∈ M) (hy : y ∈ M) :
    InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v)
      (internalSetAnd (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)))
        (internalSetComponentBody 2 internalGodelKPairBody X n p)) ↔
      x ∈ y ∧ InternalSetEval M X ε (assignmentPrepend M n (⟨x,y⟩ₖ : V) v) p := by
  have hw : ∀ i : Fin 2, (![x,y] : Fin 2 → V) i ∈ M :=
    Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))
  have hPref := internalAssignmentPrefix_valid hv hw
  have hBody := internalSetComponentBody_bounded internalGodelKPairBody_deterministic hv.1 hp
  have hFilter := restriction_filter_bounded (X := X) hv.1
  obtain ⟨h0,h1⟩ := restriction_component_terms (X := X) hv.1
  have heFilter :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v)
        (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))) ↔ x ∈ y := by
    rw [internalSetEval_rel hPref (by simp : (1 : V) ∈ (2 : V)) h0 h1,
      internalSetAtomicTruth_mem,internalSetTermValue_bvar,internalSetTermValue_bvar]
    have he0 := internalAssignmentPrefix_value hv hw (0 : Fin 2)
    have he1 := internalAssignmentPrefix_value hv hw (1 : Fin 2)
    simpa only [cast_zero_def,cast_one_def,Matrix.cons_val] using
      (show ((internalAssignmentPrefix M n ![x,y] v) ‘ (0 : V) ∈
          (internalAssignmentPrefix M n ![x,y] v) ‘ (1 : V)) ↔ x ∈ y by
        rw [show (internalAssignmentPrefix M n ![x,y] v) ‘ (0 : V) = x from he0,
          show (internalAssignmentPrefix M n ![x,y] v) ‘ (1 : V) = y from he1])
  have heBody := eval_internalSetComponentBody internalGodelKPairBody_deterministic
    hp hM hC hε hv ![x,y] hw
  have he0 : (quoteNativeTuple ![x,y]) ‘ (0 : V) = x := quoteNativeTuple_value ![x,y] 0
  have he1 : (quoteNativeTuple ![x,y]) ‘ (1 : V) = y := quoteNativeTuple_value ![x,y] 1
  rw [internalSetEval_and hPref hFilter.formula hBody.formula,heFilter]
  simpa only [he0,he1] using and_congr Iff.rfl heBody

theorem internalGodelMembershipRestrictionEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ membershipRestriction (w ‘ (0 : V)) (w ‘ (1 : V)))
      internalGodelMembershipRestrictionEnumeration := by
  refine ⟨internalGodelMembershipRestrictionPresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
    exact internalGodelProductRowsEnumeration_bounded ht
      ((restriction_filter_bounded (X := X) hn).and
        (internalSetComponentBody_bounded internalGodelKPairBody_deterministic hn hp))
  · intro X n t p ht hp M ε v hM hC hε hv
    have hBody := (restriction_filter_bounded (X := X) hv.1).and
      (internalSetComponentBody_bounded internalGodelKPairBody_deterministic hv.1 hp)
    unfold internalGodelMembershipRestrictionEnumeration
    rw [eval_internalGodelProductRowsEnumeration ht hBody hε hv]
    constructor
    · rintro ⟨x,hx,hxt,y,hy,hyt,hBoth⟩
      obtain ⟨hxy,hp'⟩ := (restriction_component_eval hp hM hC hε hv hx hy).mp hBoth
      exact ⟨⟨x,y⟩ₖ,restriction_closed_pair hC hx hy,
        kpair_mem_membershipRestriction_iff.mpr ⟨hxt,hyt,hxy⟩,hp'⟩
    · rintro ⟨a,_ha,ha,hpa⟩
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_membershipRestriction_iff.mp ha
      have hw := internalSetSubstitutionValues_mem_function ht hε hv
      have hxM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V)))) _ hx
      have hyM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V)))) _ hy
      exact ⟨x,hxM,hx,y,hyM,hy,
        (restriction_component_eval hp hM hC hε hv hxM hyM).mpr ⟨hxy,hpa⟩⟩

/-- A closed finite expression for Rel1(Bvar0)(Bvar1). -/
private def restrictionFilterExpr : SetCodeExpr :=
  .pair (.nat 0) (.pair (.nat 2) (.pair (.nat 1)
    (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 1)) .empty))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem restrictionFilterExpr_value :
    restrictionFilterExpr.value (V := V) =
      internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)) := by
  simp only [restrictionFilterExpr,SetCodeExpr.value,SetCodeExpr.value_nat,
    internalSetRel,internalSetBvar,cast_zero_def,cast_one_def]
  rfl

private def restrictionRowsWitness (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (φ.subst ![#4,#6,#7,#9,#1] ⋏
      boundedSetCodeExprGraph restrictionFilterExpr #3 ⋏
      boundedInternalSetAndGraph #2 #3 #4 ⋏
      ρ.subst ![#5,#6,#7,#8,#2,#0])))))

private theorem restrictionRowsWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (restrictionRowsWitness φ ρ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (hφ.subst ![#4,#6,#7,#9,#1])
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
          (hρ.subst ![#5,#6,#7,#8,#2,#0]))))))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem restrictionRowsWitness_eval (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (restrictionRowsWitness φ ρ) ↔
      ∃ q ∈ e 5, ∃ f ∈ e 5, ∃ Q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        (V ⊧/![q,e 1,e 2,e 4,WB] φ) ∧
        f = internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)) ∧
        Q = internalSetAnd f q ∧ V ⊧/![e 0,e 1,e 2,e 3,Q,WR] ρ := by
  have hBody (a : Fin 11 → V) :
      V ⊧/a (φ.subst ![#4,#6,#7,#9,#1]) ↔ V ⊧/![a 4,a 6,a 7,a 9,a 1] φ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#4,#6,#7,#9,#1] i : Semiterm ℒₛₑₜ Empty 11).valm V a Empty.elim) =
        ![a 4,a 6,a 7,a 9,a 1] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hRows (a : Fin 11 → V) :
      V ⊧/a (ρ.subst ![#5,#6,#7,#8,#2,#0]) ↔ V ⊧/![a 5,a 6,a 7,a 8,a 2,a 0] ρ := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#6,#7,#8,#2,#0] i : Semiterm ℒₛₑₜ Empty 11).valm V a Empty.elim) =
        ![a 5,a 6,a 7,a 8,a 2,a 0] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [restrictionRowsWitness,eval_membershipBex,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,Semiterm.val_bvar,Matrix.cons_val,hBody,hRows,
    eval_boundedSetCodeExprGraph_iff,restrictionFilterExpr_value,eval_boundedInternalSetAndGraph_iff]

local notation "φKPairBody" =>
  boundedInternalSetBinaryBodyWitness
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
    (boundedInternalSetRepeatFirstBodyWitness
      (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)

local notation "φComponent" => boundedInternalSetComponentBodyWitness 2 φKPairBody

/-- Arguments y,X,n,t,p,C. The five auxiliaries are the ordinary component
body, fixed membership filter, their conjunction, and unchanged body/row
support capsules. Every accepted output is the actual native program. -/
def boundedInternalGodelMembershipRestrictionEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    ((φComponent).subst ![#4,#6,#7,#9,#1] ⋏
      boundedSetCodeExprGraph
        (.pair (.nat 0) (.pair (.nat 2) (.pair (.nat 1)
          (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 1)) .empty))))) #3 ⋏
      boundedInternalSetAndGraph #2 #3 #4 ⋏
      boundedInternalGodelProductRowsEnumerationWitness.subst ![#5,#6,#7,#8,#2,#0])))))

theorem boundedInternalGodelMembershipRestrictionEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  have hD := boundedInternalSetDeterministicBodyWitness_membershipBounded
    boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  have hPair := boundedInternalSetBinaryBodyWitness_membershipBounded hD
    (boundedInternalSetRepeatFirstBodyWitness_membershipBounded hD) hD
  exact restrictionRowsWitness_membershipBounded
    (boundedInternalSetComponentBodyWitness_membershipBounded 2 hPair)
    boundedInternalGodelProductRowsEnumerationWitness_membershipBounded

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelMembershipRestrictionEnumerationWitness ↔
      ∃ q ∈ e 5, ∃ f ∈ e 5, ∃ Q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        (V ⊧/![q,e 1,e 2,e 4,WB] φComponent) ∧
        f = internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)) ∧
        Q = internalSetAnd f q ∧
        V ⊧/![e 0,e 1,e 2,e 3,Q,WR] boundedInternalGodelProductRowsEnumerationWitness :=
  restrictionRowsWitness_eval _ _ e

attribute [local irreducible] boundedInternalGodelMembershipRestrictionEnumerationWitness
  restrictionRowsWitness

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Both inner support capsules are kept unchanged; no child producer or
child monotonicity is needed for arbitrary outer support enlargement. -/
theorem boundedInternalGodelMembershipRestrictionEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelMembershipRestrictionEnumerationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  have hData := (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff ![y,X,n,t,p,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q,hq,f,hf,Q,hQ,WB,hWB,WR,hWR,hRest⟩ := hData
  apply (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff ![y,X,n,t,p,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q,hCD _ hq,f,hCD _ hf,Q,hCD _ hQ,WB,hCD _ hWB,WR,hCD _ hWR,hRest⟩

theorem boundedInternalGodelMembershipRestrictionEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y,X,n,t,p,C] boundedInternalGodelMembershipRestrictionEnumerationWitness) :
    y = internalGodelMembershipRestrictionEnumeration X n t p := by
  have hData := (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff ![y,X,n,t,p,C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q,_hq,f,_hf,Q,_hQ,WB,_hWB,WR,_hWR,hBody,hf,hQ,hRows⟩ := hData
  have heBody := boundedInternalSetComponentBodyWitness_sound 2 internalGodelKPairBody_production hBody
  have heRows := boundedInternalGodelProductRowsEnumerationWitness_sound hRows
  exact heRows.trans (congrArg (internalGodelProductRowsEnumeration X n t)
    (hQ.trans (congrArg₂ internalSetAnd hf heBody)))

private theorem restriction_finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Only bounded source continuations are promised. Finite arity two
makes a separate HF premise on the original argument map unnecessary. -/
theorem internalGodelMembershipRestrictionEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelMembershipRestrictionEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelMembershipRestrictionEnumeration X n t p,X,n,t,p,C]
          boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
  let q := internalSetComponentBody 2 internalGodelKPairBody X n p
  let f := internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))
  let Q := internalSetAnd f q
  obtain ⟨hq,WB,hWB,hBody⟩ := internalSetComponentBody_complete 2
    internalGodelKPairBody_production hX hn hp
  have hf : f ∈ cumulativeHierarchy (ω : V) := by
    dsimp only [f]
    rw [← restrictionFilterExpr_value]
    exact SetCodeExpr.value_mem_cumulativeHierarchy_omega (V := V) restrictionFilterExpr
  have hQ : Q ∈ cumulativeHierarchy (ω : V) := internalSetAnd_mem_cumulativeHierarchy_omega hf hq
  have hGrammar := (restriction_filter_bounded (X := X) hn).and
    (internalSetComponentBody_bounded internalGodelKPairBody_deterministic hn hp)
  obtain ⟨hy,WR,hWR,hRows⟩ := internalGodelProductRowsEnumeration_complete hX ht hGrammar.formula
  let a : Fin 5 → V := ![q,f,Q,WB,WR]
  have ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq,hf,hQ,hWB,hWR,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨hy,C,restriction_finite_hf a ha,?_⟩
  apply (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff
    ![internalGodelMembershipRestrictionEnumeration X n t p,X,n,t,p,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q,hMem 0,f,hMem 1,Q,hMem 2,WB,hMem 3,WR,hMem 4,hBody,rfl,rfl,hRows⟩

theorem internalGodelMembershipRestrictionEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelMembershipRestrictionEnumeration
      boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  refine ⟨boundedInternalGodelMembershipRestrictionEnumerationWitness_membershipBounded,
    boundedInternalGodelMembershipRestrictionEnumerationWitness_sound,
    boundedInternalGodelMembershipRestrictionEnumerationWitness_mono_support,?_⟩
  intro X n t p hX ht _htHF hp
  exact internalGodelMembershipRestrictionEnumeration_complete hX ht hp

theorem internalGodelMembershipRestrictionEnumeration_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelMembershipRestrictionEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,C] boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  constructor
  · rintro rfl
    exact (internalGodelMembershipRestrictionEnumeration_complete hX ht hp).2
  · rintro ⟨C,_hC,h⟩
    exact boundedInternalGodelMembershipRestrictionEnumerationWitness_sound h

end LO.FirstOrder.SetTheory
