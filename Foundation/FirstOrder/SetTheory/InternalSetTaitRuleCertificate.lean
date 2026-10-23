module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetNegationContainerBounded
public import Foundation.FirstOrder.SetTheory.InternalSetShiftSequentBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Every clause has arguments T,H,Γ,W; T and H remain external sets,
not members of the finite certificate support. -/
def boundedInternalSetTaitIdentityClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #2 (membershipBex #3
    (boundedInternalSetNegContainerWitness.subst ![#0,#1,#5]))

/-- The axiom leaf is factored independently of the other nine rules.
The supplied formula has argument order theory,formula,support. -/
def boundedInternalSetTaitAxiomClause (ax : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #2 (ax.subst ![#1,#0,#4])

def boundedInternalSetTaitVerumClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #2 (boundedInternalSetVerumGraph #0)

def boundedInternalSetTaitAndClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #4
    (membershipBex #4 (membershipBex #5
      (boundedInternalSetAndGraph #2 #4 #3 ⋏
        (boundedInsertGraph #1 #4 #7 ⋏ boundedInsertGraph #0 #3 #7))))))

def boundedInternalSetTaitOrClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #4
    (membershipBex #6 (membershipBex #5
      (boundedInternalSetOrGraph #2 #4 #3 ⋏
        (boundedInsertGraph #1 #3 #7 ⋏ boundedInsertGraph #0 #4 #1))))))

def boundedInternalSetTaitAllClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #3 (membershipBex #5
    (membershipBex #6 (membershipBex #5
      (boundedInternalSetAllGraph #3 #4 ⋏
        (boundedInternalSetSyntacticFreeWitness.subst ![#2,#4,#8] ⋏
          (boundedInternalSetShiftSequentWitness.subst ![#1,#7,#8] ⋏
            boundedInsertGraph #0 #2 #1)))))))

def boundedInternalSetTaitExsClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #4
    (membershipBex #6 (membershipBex #5
      (boundedInternalSetExsGraph #2 #4 ⋏
        (boundedInternalSetSyntacticSubstWitness.subst ![#1,#3,#4,#8] ⋏
          boundedInsertGraph #0 #1 #7))))))

def boundedInternalSetTaitWeakeningClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0,#4]))

def boundedInternalSetTaitShiftClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (boundedInternalSetShiftSequentWitness.subst ![#3,#0,#4])

def boundedInternalSetTaitCutClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #3 (membershipBex #4
    (boundedInternalSetNegContainerWitness.subst ![#2,#3,#7] ⋏
      (boundedInsertGraph #1 #3 #6 ⋏ (boundedInsertGraph #0 #2 #6 ⋏
        boundedInternalSetSequentContainerWitness.subst ![#1,#7]))))))

/-- The actual ten native Tait branches, with only the axiom predicate
abstracted. There is no raw syntax recognizer or unbounded graph call in
the checking matrix when that supplied predicate is membership-bounded. -/
def boundedInternalSetTaitRuleWitnessWithAxiom (ax : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetSequentContainerWitness.subst ![#2,#3] ⋏
    (boundedInternalSetTaitIdentityClause ⋎ boundedInternalSetTaitAxiomClause ax ⋎
      boundedInternalSetTaitVerumClause ⋎ boundedInternalSetTaitAndClause ⋎
      boundedInternalSetTaitOrClause ⋎ boundedInternalSetTaitAllClause ⋎
      boundedInternalSetTaitExsClause ⋎ boundedInternalSetTaitWeakeningClause ⋎
      boundedInternalSetTaitShiftClause ⋎ boundedInternalSetTaitCutClause)

def boundedInternalSetTaitAxiomMembership : Semisentence ℒₛₑₜ 3 :=
  Semiformula.rel Language.Set.Rel.mem ![#1,#0]

def boundedInternalSetTaitRuleWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetTaitRuleWitnessWithAxiom boundedInternalSetTaitAxiomMembership

theorem boundedInternalSetTaitIdentityClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitIdentityClause :=
  .bex #2 (.bex #3 (boundedInternalSetNegContainerWitness_membershipBounded.subst _))

theorem boundedInternalSetTaitAxiomClause_membershipBounded {ax : Semisentence ℒₛₑₜ 3}
    (hax : IsMembershipBounded ax) : IsMembershipBounded (boundedInternalSetTaitAxiomClause ax) :=
  .bex #2 (hax.subst _)

theorem boundedInternalSetTaitVerumClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitVerumClause :=
  .bex #2 (boundedInternalSetVerumGraph_membershipBounded _)

theorem boundedInternalSetTaitAndClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitAndClause :=
  .bex #3 (.bex #4 (.bex #4 (.bex #4 (.bex #5
    (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _) (boundedInsertGraph_membershipBounded _ _ _)))))))

theorem boundedInternalSetTaitOrClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitOrClause :=
  .bex #3 (.bex #4 (.bex #4 (.bex #6 (.bex #5
    (.and (boundedInternalSetOrGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _) (boundedInsertGraph_membershipBounded _ _ _)))))))

theorem boundedInternalSetTaitAllClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitAllClause :=
  .bex #3 (.bex #3 (.bex #5 (.bex #6 (.bex #5
    (.and (boundedInternalSetAllGraph_membershipBounded _ _)
      (.and (boundedInternalSetSyntacticFreeWitness_membershipBounded.subst _)
        (.and (boundedInternalSetShiftSequentWitness_membershipBounded.subst _)
          (boundedInsertGraph_membershipBounded _ _ _))))))))

theorem boundedInternalSetTaitExsClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitExsClause :=
  .bex #3 (.bex #4 (.bex #4 (.bex #6 (.bex #5
    (.and (boundedInternalSetExsGraph_membershipBounded _ _)
      (.and (boundedInternalSetSyntacticSubstWitness_membershipBounded.subst _)
        (boundedInsertGraph_membershipBounded _ _ _)))))))

theorem boundedInternalSetTaitWeakeningClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitWeakeningClause :=
  .bex #1 (.ball #0 (.rel _ _))

theorem boundedInternalSetTaitShiftClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitShiftClause :=
  .bex #1 (boundedInternalSetShiftSequentWitness_membershipBounded.subst _)

theorem boundedInternalSetTaitCutClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitCutClause :=
  .bex #3 (.bex #4 (.bex #3 (.bex #4
    (.and (boundedInternalSetNegContainerWitness_membershipBounded.subst _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (boundedInternalSetSequentContainerWitness_membershipBounded.subst _)))))))

theorem boundedInternalSetTaitRuleWitnessWithAxiom_membershipBounded
    {ax : Semisentence ℒₛₑₜ 3} (hax : IsMembershipBounded ax) :
    IsMembershipBounded (boundedInternalSetTaitRuleWitnessWithAxiom ax) :=
  .and (boundedInternalSetSequentContainerWitness_membershipBounded.subst _)
    (.or boundedInternalSetTaitIdentityClause_membershipBounded
      (.or (boundedInternalSetTaitAxiomClause_membershipBounded hax)
        (.or boundedInternalSetTaitVerumClause_membershipBounded
          (.or boundedInternalSetTaitAndClause_membershipBounded
            (.or boundedInternalSetTaitOrClause_membershipBounded
              (.or boundedInternalSetTaitAllClause_membershipBounded
                (.or boundedInternalSetTaitExsClause_membershipBounded
                  (.or boundedInternalSetTaitWeakeningClause_membershipBounded
                    (.or boundedInternalSetTaitShiftClause_membershipBounded
                      boundedInternalSetTaitCutClause_membershipBounded)))))))))

theorem boundedInternalSetTaitAxiomMembership_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitAxiomMembership := .rel _ _

theorem boundedInternalSetTaitRuleWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitRuleWitness :=
  boundedInternalSetTaitRuleWitnessWithAxiom_membershipBounded
    boundedInternalSetTaitAxiomMembership_membershipBounded

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetTaitIdentityClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitIdentityClause ↔
      ∃ p ∈ e 2, ∃ q ∈ e 2, V ⊧/![q,p,e 3] boundedInternalSetNegContainerWitness := by
  simp [-Defined.eval_iff,boundedInternalSetTaitIdentityClause,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetTaitAxiomClause_iff (ax : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetTaitAxiomClause ax) ↔
      ∃ p ∈ e 2, V ⊧/![e 0,p,e 3] ax := by
  simp [-Defined.eval_iff,boundedInternalSetTaitAxiomClause,Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetTaitVerumClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitVerumClause ↔ (internalSetVerum : V) ∈ e 2 := by
  simp [-Defined.eval_iff,boundedInternalSetTaitVerumClause,eval_boundedInternalSetVerumGraph_iff]

theorem eval_boundedInternalSetTaitAndClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitAndClause ↔
      ∃ p ∈ e 3, ∃ q ∈ e 3, ∃ a ∈ e 2, ∃ P ∈ e 1, ∃ Q ∈ e 1,
        a = internalSetAnd p q ∧ P = insert p (e 2) ∧ Q = insert q (e 2) := by
  simp [-Defined.eval_iff,boundedInternalSetTaitAndClause,eval_boundedInternalSetAndGraph_iff,
    eval_boundedInsertGraph_iff]

theorem eval_boundedInternalSetTaitOrClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitOrClause ↔
      ∃ p ∈ e 3, ∃ q ∈ e 3, ∃ a ∈ e 2, ∃ u ∈ e 3, ∃ P ∈ e 1,
        a = internalSetOr p q ∧ u = insert q (e 2) ∧ P = insert p u := by
  simp [-Defined.eval_iff,boundedInternalSetTaitOrClause,eval_boundedInternalSetOrGraph_iff,
    eval_boundedInsertGraph_iff]

theorem eval_boundedInternalSetTaitAllClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitAllClause ↔
      ∃ p ∈ e 3, ∃ a ∈ e 2, ∃ f ∈ e 3, ∃ S ∈ e 3, ∃ P ∈ e 1,
        a = internalSetAll p ∧ (V ⊧/![f,p,e 3] boundedInternalSetSyntacticFreeWitness) ∧
          (V ⊧/![S,e 2,e 3] boundedInternalSetShiftSequentWitness) ∧ P = insert f S := by
  simp [-Defined.eval_iff,boundedInternalSetTaitAllClause,eval_boundedInternalSetAllGraph_iff,
    eval_boundedInsertGraph_iff,Matrix.constant_eq_singleton,
    -eval_boundedInternalSetSyntacticFreeWitness_iff]

theorem eval_boundedInternalSetTaitExsClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitExsClause ↔
      ∃ p ∈ e 3, ∃ t ∈ e 3, ∃ a ∈ e 2, ∃ s ∈ e 3, ∃ P ∈ e 1,
        a = internalSetExs p ∧ (V ⊧/![s,t,p,e 3] boundedInternalSetSyntacticSubstWitness) ∧
          P = insert s (e 2) := by
  simp [-Defined.eval_iff,boundedInternalSetTaitExsClause,eval_boundedInternalSetExsGraph_iff,
    eval_boundedInsertGraph_iff,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetTaitWeakeningClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitWeakeningClause ↔ ∃ Δ ∈ e 1, Δ ⊆ e 2 := by
  simp [-Defined.eval_iff,boundedInternalSetTaitWeakeningClause,subset_def]
  simp [standardStructure]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetTaitShiftClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitShiftClause ↔
      ∃ Δ ∈ e 1, V ⊧/![e 2,Δ,e 3] boundedInternalSetShiftSequentWitness := by
  simp [-Defined.eval_iff,boundedInternalSetTaitShiftClause,Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetTaitCutClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitCutClause ↔
      ∃ p ∈ e 3, ∃ n ∈ e 3, ∃ P ∈ e 1, ∃ Q ∈ e 1,
        (V ⊧/![n,p,e 3] boundedInternalSetNegContainerWitness) ∧ P = insert p (e 2) ∧
          Q = insert n (e 2) ∧ (V ⊧/![P,e 3] boundedInternalSetSequentContainerWitness) := by
  simp [-Defined.eval_iff,boundedInternalSetTaitCutClause,eval_boundedInsertGraph_iff,
    Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] theorem eval_boundedInternalSetTaitAxiomMembership_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTaitAxiomMembership ↔ e 1 ∈ e 0 := by
  simp [boundedInternalSetTaitAxiomMembership,standardStructure]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetTaitRuleWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitRuleWitness ↔
      (V ⊧/![e 2,e 3] boundedInternalSetSequentContainerWitness) ∧
        ((V ⊧/e boundedInternalSetTaitIdentityClause) ∨
          (V ⊧/e (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership)) ∨
          (V ⊧/e boundedInternalSetTaitVerumClause) ∨ (V ⊧/e boundedInternalSetTaitAndClause) ∨
          (V ⊧/e boundedInternalSetTaitOrClause) ∨ (V ⊧/e boundedInternalSetTaitAllClause) ∨
          (V ⊧/e boundedInternalSetTaitExsClause) ∨ (V ⊧/e boundedInternalSetTaitWeakeningClause) ∨
          (V ⊧/e boundedInternalSetTaitShiftClause) ∨ (V ⊧/e boundedInternalSetTaitCutClause)) := by
  simp [-Defined.eval_iff,boundedInternalSetTaitRuleWitness,boundedInternalSetTaitRuleWitnessWithAxiom,
    Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

private theorem free_witness_mono {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,p,W] boundedInternalSetSyntacticFreeWitness) :
    V ⊧/![y,p,D] boundedInternalSetSyntacticFreeWitness := by
  apply (eval_boundedInternalSetSyntacticFreeWitness_iff ![y,p,D]).mpr
  exact boundedInternalSetSyntacticOperationWitness_mono_support .free hWD
    ((eval_boundedInternalSetSyntacticFreeWitness_iff ![y,p,W]).mp h)

private theorem subst_witness_mono {y t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,t,p,W] boundedInternalSetSyntacticSubstWitness) :
    V ⊧/![y,t,p,D] boundedInternalSetSyntacticSubstWitness :=
  boundedInternalSetSyntacticOperationWitness_mono_support .subst hWD h

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem identity_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitIdentityClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitIdentityClause := by
  obtain ⟨p,hp,q,hq,hNeg⟩ := (eval_boundedInternalSetTaitIdentityClause_iff ![T,H,Γ,W]).mp h
  exact (eval_boundedInternalSetTaitIdentityClause_iff ![T,H,Γ,D]).mpr
    ⟨p,hp,q,hq,boundedInternalSetNegContainerWitness_mono_support (y := q) (p := p) hWD hNeg⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem axiom_clause_mono {T H Γ W D : V} (_hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership)) :
    V ⊧/![T,H,Γ,D] (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership) := by
  obtain ⟨p,hp,hAx⟩ := (eval_boundedInternalSetTaitAxiomClause_iff boundedInternalSetTaitAxiomMembership ![T,H,Γ,W]).mp h
  have hpT : p ∈ T := (eval_boundedInternalSetTaitAxiomMembership_iff ![T,p,W]).mp hAx
  exact (eval_boundedInternalSetTaitAxiomClause_iff boundedInternalSetTaitAxiomMembership ![T,H,Γ,D]).mpr
    ⟨p,hp,(eval_boundedInternalSetTaitAxiomMembership_iff ![T,p,D]).mpr hpT⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem verum_clause_mono {T H Γ W D : V} (_hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitVerumClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitVerumClause := by
  exact (eval_boundedInternalSetTaitVerumClause_iff ![T,H,Γ,D]).mpr
    ((eval_boundedInternalSetTaitVerumClause_iff ![T,H,Γ,W]).mp h)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem and_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitAndClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitAndClause := by
  obtain ⟨p,hp,q,hq,a,ha,P,hP,Q,hQ,hBody⟩ := (eval_boundedInternalSetTaitAndClause_iff ![T,H,Γ,W]).mp h
  exact (eval_boundedInternalSetTaitAndClause_iff ![T,H,Γ,D]).mpr
    ⟨p,hWD _ hp,q,hWD _ hq,a,ha,P,hP,Q,hQ,hBody⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem or_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitOrClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitOrClause := by
  obtain ⟨p,hp,q,hq,a,ha,u,hu,P,hP,hBody⟩ := (eval_boundedInternalSetTaitOrClause_iff ![T,H,Γ,W]).mp h
  exact (eval_boundedInternalSetTaitOrClause_iff ![T,H,Γ,D]).mpr
    ⟨p,hWD _ hp,q,hWD _ hq,a,ha,u,hWD _ hu,P,hP,hBody⟩

private theorem all_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitAllClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitAllClause := by
  obtain ⟨p,hp,a,ha,f,hf,S,hS,P,hP,hEq,hFree,hShift,hInsert⟩ :=
    (eval_boundedInternalSetTaitAllClause_iff ![T,H,Γ,W]).mp h
  exact (eval_boundedInternalSetTaitAllClause_iff ![T,H,Γ,D]).mpr
    ⟨p,hWD _ hp,a,ha,f,hWD _ hf,S,hWD _ hS,P,hP,hEq,free_witness_mono (y := f) (p := p) hWD hFree,
      boundedInternalSetShiftSequentWitness_mono_support hWD hShift,hInsert⟩

private theorem exs_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitExsClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitExsClause := by
  obtain ⟨p,hp,t,ht,a,ha,s,hs,P,hP,hEq,hSubst,hInsert⟩ :=
    (eval_boundedInternalSetTaitExsClause_iff ![T,H,Γ,W]).mp h
  exact (eval_boundedInternalSetTaitExsClause_iff ![T,H,Γ,D]).mpr
    ⟨p,hWD _ hp,t,hWD _ ht,a,ha,s,hWD _ hs,P,hP,hEq,subst_witness_mono (y := s) (t := t) (p := p) hWD hSubst,hInsert⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem weakening_clause_mono {T H Γ W D : V} (_hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitWeakeningClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitWeakeningClause := by
  exact (eval_boundedInternalSetTaitWeakeningClause_iff ![T,H,Γ,D]).mpr
    ((eval_boundedInternalSetTaitWeakeningClause_iff ![T,H,Γ,W]).mp h)

private theorem shift_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitShiftClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitShiftClause := by
  obtain ⟨Δ,hΔ,hShift⟩ := (eval_boundedInternalSetTaitShiftClause_iff ![T,H,Γ,W]).mp h
  exact (eval_boundedInternalSetTaitShiftClause_iff ![T,H,Γ,D]).mpr
    ⟨Δ,hΔ,boundedInternalSetShiftSequentWitness_mono_support hWD hShift⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem cut_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitCutClause) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitCutClause := by
  obtain ⟨p,hp,n,hn,P,hP,Q,hQ,hNeg,hPEq,hQEq,hParse⟩ :=
    (eval_boundedInternalSetTaitCutClause_iff ![T,H,Γ,W]).mp h
  exact (eval_boundedInternalSetTaitCutClause_iff ![T,H,Γ,D]).mpr
    ⟨p,hWD _ hp,n,hWD _ hn,P,hP,Q,hQ,
      boundedInternalSetNegContainerWitness_mono_support hWD hNeg,hPEq,hQEq,
      boundedInternalSetSequentContainerWitness_mono_support hWD hParse⟩

theorem boundedInternalSetTaitRuleWitness_mono_support {T H Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness) :
    V ⊧/![T,H,Γ,D] boundedInternalSetTaitRuleWitness := by
  obtain ⟨hΓ,hRule⟩ := (eval_boundedInternalSetTaitRuleWitness_iff ![T,H,Γ,W]).mp h
  apply (eval_boundedInternalSetTaitRuleWitness_iff ![T,H,Γ,D]).mpr
  refine ⟨boundedInternalSetSequentContainerWitness_mono_support hWD hΓ,?_⟩
  exact Or.imp (identity_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
    (Or.imp (axiom_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
      (Or.imp (verum_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
        (Or.imp (and_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
          (Or.imp (or_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
            (Or.imp (all_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
              (Or.imp (exs_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
                (Or.imp (weakening_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
                  (Or.imp (shift_clause_mono (T := T) (H := H) (Γ := Γ) hWD) (cut_clause_mono (T := T) (H := H) (Γ := Γ) hWD))))))))) hRule

end LO.FirstOrder.SetTheory
