module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenaming
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenameBounded
public import Foundation.FirstOrder.SetTheory.BoundedSetCodeExpr

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed external number of universal constructors, with every
intermediate payload bounded intrinsically by its output pair. The raw
input remains arbitrary native syntax; this is not native omega iteration. -/
def boundedInternalSetAllIterGraph (r : ℕ) (y p : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  match r with
  | 0 => Semiformula.rel Language.Set.Rel.eq ![y,p]
  | r + 1 => boundedTaggedPayloadGraph 6 y
      (boundedInternalSetAllIterGraph r #0 (Rew.bShift p))

theorem boundedInternalSetAllIterGraph_membershipBounded (r : ℕ)
    (y p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetAllIterGraph r y p) := by
  induction r generalizing n with
  | zero => exact .rel _ _
  | succ r ih =>
    exact boundedTaggedPayloadGraph_membershipBounded 6 y (ih _ _)

/-- The fixed external guard is negated externally and quoted literally.
No new boundedness assertion is made for the old native negation graph. -/
def internalSetClosedGraphNegGuardExpr {n m : ℕ} (σ : Fin n → Fin m) : SetCodeExpr :=
  setFormulaCodeExpr (∼internalSetClosedGraphGuard σ)

/-- Exact plain-variable graph application, with all renaming auxiliaries
and the three local intermediate codes bounded by one common container.
The renaming certificate supplies the raw-input HF guard. -/
def boundedInternalSetClosedGraphCallWitness {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    ((boundedInternalSetClosedBoundRenameWitness (fun i : Fin n ↦ i.addCast m)).subst ![#2,#4,#5] ⋏
      boundedSetCodeExprGraph (internalSetClosedGraphNegGuardExpr σ) #1 ⋏
        boundedInternalSetOrGraph #0 #1 #2 ⋏ boundedInternalSetAllIterGraph n #3 #0)))

theorem boundedInternalSetClosedGraphCallWitness_membershipBounded {n m : ℕ}
    (σ : Fin n → Fin m) : IsMembershipBounded ((boundedInternalSetClosedGraphCallWitness σ)) :=
  .bex #2 (.bex #3 (.bex #4
    (.and ((boundedInternalSetClosedBoundRenameWitness_membershipBounded _).subst _)
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedInternalSetOrGraph_membershipBounded _ _ _)
          (boundedInternalSetAllIterGraph_membershipBounded _ _ _))))))

/-- Applying the closed bounded template to arbitrary native terms does
not introduce graph-call quantifiers or restrict the free-variable type. -/
def boundedInternalSetClosedGraphCallGraph {n m : ℕ} (σ : Fin n → Fin m)
    (y p C : Semiterm ℒₛₑₜ ξ k) : Semiformula ℒₛₑₜ ξ k :=
  Rew.bind ![y,p,C] Empty.elim ▹ (boundedInternalSetClosedGraphCallWitness σ)

theorem boundedInternalSetClosedGraphCallGraph_membershipBounded {n m : ℕ}
    (σ : Fin n → Fin m) (y p C : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalSetClosedGraphCallGraph σ y p C) :=
  (boundedInternalSetClosedGraphCallWitness_membershipBounded σ).apply _

/-- The common container is an unrestricted existential. Only its
matrix is claimed membership-bounded; the native input is HF-guarded. -/
def internalSetClosedGraphCallCertificateGraph {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ((boundedInternalSetClosedGraphCallWitness σ)).subst ![#1,#2,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_boundedInternalSetAllIterGraph_iff (r : ℕ)
    (y p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetAllIterGraph r y p) ↔
      y.valm V e ε = internalSetAllClosure (p.valm V e ε) (r : V) := by
  induction r generalizing n with
  | zero =>
    simp [boundedInternalSetAllIterGraph]
    rfl
  | succ r ih =>
    rw [boundedInternalSetAllIterGraph,eval_boundedTaggedPayloadGraph_iff]
    simp [ih,num_succ_def,internalSetAllClosure_succ _ (ofNat_mem_ω r),internalSetAll]

theorem internalSetClosedGraphNegGuardExpr_value {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedGraphNegGuardExpr σ).value (V := V) =
      internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ)) := by
  rw [internalSetClosedGraphNegGuardExpr,value_setFormulaCodeExpr]
  exact (internalSetNeg_quoteFormula Empty.elim (internalSetClosedGraphGuard σ)).symm

theorem internalSetAllClosure_nat_mem_cumulativeHierarchy_omega (r : ℕ) {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetAllClosure p (r : V) ∈ cumulativeHierarchy (ω : V) := by
  induction r with
  | zero =>
    change internalSetAllClosure p (0 : V) ∈ cumulativeHierarchy (ω : V)
    simpa only [internalSetAllClosure_zero] using hp
  | succ r ih =>
    rw [num_succ_def,internalSetAllClosure_succ _ (ofNat_mem_ω r)]
    exact internalSetAll_mem_cumulativeHierarchy_omega ih

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetClosedGraphCallGraph_iff {n m : ℕ}
    (σ : Fin n → Fin m) (y p C : Semiterm ℒₛₑₜ ξ k) (e : Fin k → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetClosedGraphCallGraph σ y p C) ↔
      V ⊧/![y.valm V e ε,p.valm V e ε,C.valm V e ε]
        (boundedInternalSetClosedGraphCallWitness σ) := by
  simp [boundedInternalSetClosedGraphCallGraph,Semiformula.eval_rew,Function.comp_def,
    Empty.eq_elim,Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetClosedGraphCallWitness_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetClosedGraphCallWitness σ) ↔
      ∃ q ∈ e 2, ∃ a ∈ e 2, ∃ b ∈ e 2,
        (V ⊧/![q,e 1,e 2] (boundedInternalSetClosedBoundRenameWitness
          (fun i : Fin n ↦ i.addCast m))) ∧
          a = (internalSetClosedGraphNegGuardExpr σ).value ∧
            b = internalSetOr a q ∧ e 0 = internalSetAllClosure b (n : V) := by
  simp [-Defined.eval_iff,boundedInternalSetClosedGraphCallWitness,eval_boundedSetCodeExprGraph_iff,
    eval_boundedInternalSetOrGraph_iff,eval_boundedInternalSetAllIterGraph_iff,
    Matrix.constant_eq_singleton]

theorem boundedInternalSetClosedGraphCallWitness_mono_support {n m : ℕ}
    {σ : Fin n → Fin m} {y p C D : V} (hCD : C ⊆ D)
    (hAccept : V ⊧/![y,p,C] (boundedInternalSetClosedGraphCallWitness σ)) :
    V ⊧/![y,p,D] (boundedInternalSetClosedGraphCallWitness σ) := by
  obtain ⟨q,hq,a,ha,b,hb,hRename,hA,hB,hY⟩ :=
    (eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mp hAccept
  exact (eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mpr
    ⟨q,hCD _ hq,a,hCD _ ha,b,hCD _ hb,
      boundedInternalSetClosedBoundRenameWitness_mono_support _ hCD hRename,hA,hB,hY⟩

/-- The original raw native operation is retained literally, including
the graph guard's trailing verum and the fixed number of outer binders. -/
theorem boundedInternalSetClosedGraphCallWitness_sound {n m : ℕ}
    {σ : Fin n → Fin m} {y p C : V}
    (hAccept : V ⊧/![y,p,C] (boundedInternalSetClosedGraphCallWitness σ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetClosedGraphCall σ p := by
  obtain ⟨q,_hq,a,_ha,b,_hb,hRename,hA,hB,hY⟩ :=
    (eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mp hAccept
  obtain ⟨hp,hQ⟩ := boundedInternalSetClosedBoundRenameWitness_sound _ hRename
  refine ⟨hp,?_⟩
  simpa only [hB,hA,hQ,internalSetClosedGraphNegGuardExpr_value,
    internalSetClosedGraphCall,internalSetImp] using hY

private theorem negGuard_mem_hf {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedGraphNegGuardExpr σ).value (V := V) ∈ cumulativeHierarchy (ω : V) := by
  exact (internalSetClosedGraphNegGuardExpr σ).value_mem_cumulativeHierarchy_omega

theorem internalSetClosedGraphCall_mem_cumulativeHierarchy_omega {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetClosedGraphCall σ p ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetClosedGraphCall internalSetImp
  apply internalSetAllClosure_nat_mem_cumulativeHierarchy_omega
  apply internalSetOr_mem_cumulativeHierarchy_omega
  · simpa only [internalSetClosedGraphNegGuardExpr_value] using negGuard_mem_hf (V := V) σ
  · exact internalSetClosedBoundRename_mem_cumulativeHierarchy_omega _ hp

/-- Raw HF input suffices. No native grammar condition or external
standardness is required, and the full omega-indexed table is not named. -/
theorem exists_hf_boundedInternalSetClosedGraphCallWitness {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetClosedGraphCall σ p,p,C] (boundedInternalSetClosedGraphCallWitness σ) := by
  obtain ⟨E,hE,hRename⟩ :=
    exists_hf_boundedInternalSetClosedBoundRenameWitness (fun i : Fin n ↦ i.addCast m) hp
  let q : V := internalSetClosedBoundRename (fun i : Fin n ↦ i.addCast m) p
  let a : V := (internalSetClosedGraphNegGuardExpr σ).value
  let b : V := internalSetOr a q
  let C := insert q (insert a (insert b E))
  have hq : q ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedBoundRename_mem_cumulativeHierarchy_omega _ hp
  have ha : a ∈ cumulativeHierarchy (ω : V) := negGuard_mem_hf σ
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetOr_mem_cumulativeHierarchy_omega ha hq
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hq
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ha
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hb hE))
  have hEC : E ⊆ C := by intro x hx; simp [C,hx]
  refine ⟨C,hC,(eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mpr ?_⟩
  refine ⟨q,by simp [C],a,by simp [C],b,by simp [C],
    boundedInternalSetClosedBoundRenameWitness_mono_support _ hEC hRename,rfl,rfl,?_⟩
  simp only [internalSetClosedGraphCall,internalSetImp,b,a,q,internalSetClosedGraphNegGuardExpr_value]
  rfl

theorem exists_boundedInternalSetClosedGraphCallWitness {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C, V ⊧/![internalSetClosedGraphCall σ p,p,C] (boundedInternalSetClosedGraphCallWitness σ) := by
  obtain ⟨C,_hC,hAccept⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness σ hp
  exact ⟨C,hAccept⟩

theorem internalSetClosedGraphCall_eq_iff_hf_bounded_certificate {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetClosedGraphCall σ p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y,p,C] (boundedInternalSetClosedGraphCallWitness σ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetClosedGraphCallWitness σ hp
  · rintro ⟨C,_hC,hAccept⟩
    exact (boundedInternalSetClosedGraphCallWitness_sound hAccept).2

@[simp] theorem eval_internalSetClosedGraphCallCertificateGraph_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetClosedGraphCallCertificateGraph σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetClosedGraphCall σ (e 1) := by
  have hEval : V ⊧/e (internalSetClosedGraphCallCertificateGraph σ) ↔
      ∃ C, V ⊧/![e 0,e 1,C] (boundedInternalSetClosedGraphCallWitness σ) := by
    simp [internalSetClosedGraphCallCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨C,hAccept⟩
    exact boundedInternalSetClosedGraphCallWitness_sound hAccept
  · rintro ⟨hp,hy⟩
    obtain ⟨C,hAccept⟩ := exists_boundedInternalSetClosedGraphCallWitness σ hp
    exact ⟨C,hy.symm ▸ hAccept⟩

instance internalSetClosedGraphCallCertificateGraph.defined {n m : ℕ}
    (σ : Fin n → Fin m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetClosedGraphCall σ p) via (internalSetClosedGraphCallCertificateGraph σ) :=
  ⟨eval_internalSetClosedGraphCallCertificateGraph_iff σ⟩

theorem eval_internalSetClosedGraphCallCertificateGraph_iff_original {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetClosedGraphCallCertificateGraph σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ V ⊧/e (internalSetClosedGraphCall.dfn σ) := by
  simp

end LO.FirstOrder.SetTheory
