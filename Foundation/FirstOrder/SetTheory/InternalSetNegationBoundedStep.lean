module

public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.InternalSetNegationLocal
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

def boundedNegTagged (k : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (boundedNumeralGraph k #0 ⋏ boundedKPairGraph #1 #0 #2)

private theorem boundedNegTagged_mb (k : ℕ) : IsMembershipBounded (boundedNegTagged k) :=
  .bex #2 (.and (boundedNumeralGraph_membershipBounded _ _) (boundedKPairGraph_membershipBounded _ _ _))

def boundedNegConstant (k : ℕ) : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (boundedNumeralGraph 0 #0 ⋏ (boundedNegTagged k).subst ![#1,#0,#2])

private theorem boundedNegConstant_mb (k : ℕ) : IsMembershipBounded (boundedNegConstant k) :=
  .bex #1 (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegTagged_mb k).subst _))

def boundedNegBinary (k : ℕ) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #4 (membershipBex #5
    (boundedPi1Graph #1 #3 ⋏ (boundedPi2Graph #0 #3 ⋏
      membershipBex #7 (membershipBex #8
        (boundedValueGraph #1 #6 #3 ⋏ (boundedValueGraph #0 #6 #2 ⋏
          membershipBex #7 (boundedKPairGraph #0 #2 #1 ⋏
            (boundedNegTagged k).subst ![#5,#0,#8])))))))

private theorem boundedNegBinary_mb (k : ℕ) : IsMembershipBounded (boundedNegBinary k) :=
  .bex #4 (.bex #5 (.and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.bex #7 (.bex #8 (.and (boundedValueGraph_membershipBounded _ _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.bex #7 (.and (boundedKPairGraph_membershipBounded _ _ _)
            ((boundedNegTagged_mb k).subst _))))))))))

def boundedNegUnary (k : ℕ) : Semisentence ℒₛₑₜ 6 :=
  Semiformula.rel Language.Set.Rel.mem ![#1,#4] ⋏
    membershipBex #5 (boundedValueGraph #0 #3 #2 ⋏ (boundedNegTagged k).subst ![#1,#0,#4])

private theorem boundedNegUnary_mb (k : ℕ) : IsMembershipBounded (boundedNegUnary k) :=
  .and (.rel _ _) (.bex #5 (.and (boundedValueGraph_membershipBounded _ _ _)
    ((boundedNegTagged_mb k).subst _)))

def boundedNegNoTag : Semisentence ℒₛₑₜ 1 :=
  ∼(boundedNumeralGraph 0 #0 ⋎ boundedNumeralGraph 1 #0 ⋎
    boundedNumeralGraph 2 #0 ⋎ boundedNumeralGraph 3 #0 ⋎
    boundedNumeralGraph 4 #0 ⋎ boundedNumeralGraph 5 #0 ⋎
    boundedNumeralGraph 6 #0 ⋎ boundedNumeralGraph 7 #0)

private theorem boundedNegNoTag_mb : IsMembershipBounded boundedNegNoTag :=
  (IsMembershipBounded.or (boundedNumeralGraph_membershipBounded _ _)
    (.or (boundedNumeralGraph_membershipBounded _ _)
      (.or (boundedNumeralGraph_membershipBounded _ _)
        (.or (boundedNumeralGraph_membershipBounded _ _)
          (.or (boundedNumeralGraph_membershipBounded _ _)
            (.or (boundedNumeralGraph_membershipBounded _ _)
              (.or (boundedNumeralGraph_membershipBounded _ _)
                (boundedNumeralGraph_membershipBounded _ _)))))))).neg

/-- Literal bounded closure conditions for the auxiliary support: all
total projections stay in the support, and the finite constructor tags
are available. This does not assert that the support is HF. -/
def boundedInternalSetNegSupport : Semisentence ℒₛₑₜ 1 :=
  membershipBex #0 (boundedNumeralGraph 7 #0) ⋏
    membershipBall #0
      (membershipBex #1 (boundedPi1Graph #0 #1) ⋏
        membershipBex #1 (boundedPi2Graph #0 #1))

theorem boundedInternalSetNegSupport_membershipBounded :
    IsMembershipBounded boundedInternalSetNegSupport :=
  .and (.bex #0 (boundedNumeralGraph_membershipBounded _ _))
    (.ball #0 (.and (.bex #1 (boundedPi1Graph_membershipBounded _ _))
      (.bex #1 (boundedPi2Graph_membershipBounded _ _))))

/-- Exact raw negation step, with explicit support, domain and value
bounds. Recursive children must have domain entries; malformed projection
tags retain the actual native empty default. No grammar is assumed. -/
def boundedInternalSetNegStep : Semisentence ℒₛₑₜ 6 :=
  membershipBex #3 (membershipBex #4
    (boundedPi1Graph #1 #3 ⋏ (boundedPi2Graph #0 #3 ⋏ (
      (boundedNumeralGraph 0 #1 ⋏ (boundedNegTagged 1).subst ![#2,#0,#5]) ⋎
      (boundedNumeralGraph 1 #1 ⋏ (boundedNegTagged 0).subst ![#2,#0,#5]) ⋎
      (boundedNumeralGraph 2 #1 ⋏ (boundedNegConstant 3).subst ![#2,#5]) ⋎
      (boundedNumeralGraph 3 #1 ⋏ (boundedNegConstant 2).subst ![#2,#5]) ⋎
      (boundedNumeralGraph 4 #1 ⋏ (boundedNegBinary 5).subst ![#2,#0,#4,#5,#6,#7]) ⋎
      (boundedNumeralGraph 5 #1 ⋏ (boundedNegBinary 4).subst ![#2,#0,#4,#5,#6,#7]) ⋎
      (boundedNumeralGraph 6 #1 ⋏ (boundedNegUnary 7).subst ![#2,#0,#4,#5,#6,#7]) ⋎
      (boundedNumeralGraph 7 #1 ⋏ (boundedNegUnary 6).subst ![#2,#0,#4,#5,#6,#7]) ⋎
      (boundedNegNoTag.subst ![#1] ⋏ membershipBall #2 ⊥)))))

theorem boundedInternalSetNegStep_membershipBounded :
    IsMembershipBounded boundedInternalSetNegStep :=
  .bex #3 (.bex #4 (.and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegTagged_mb 1).subst _))
        (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegTagged_mb 0).subst _))
          (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegConstant_mb 3).subst _))
            (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegConstant_mb 2).subst _))
              (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegBinary_mb 5).subst _))
                (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegBinary_mb 4).subst _))
                  (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegUnary_mb 7).subst _))
                    (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegUnary_mb 6).subst _))
                      (.and (boundedNegNoTag_mb.subst _) (.ball #2 .falsum)))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons {ξ : Type*} {n k : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] := by
  funext i
  exact Fin.elim0 i

private theorem eval_boundedNegTagged (k : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedNegTagged k) ↔ (k : V) ∈ e 2 ∧ e 0 = ⟨(k : V),e 1⟩ₖ := by
  simp [boundedNegTagged,eval_boundedNumeralGraph_iff,eval_boundedKPairGraph_iff]

private theorem eval_boundedNegConstant (k : ℕ) (e : Fin 2 → V) :
    V ⊧/e (boundedNegConstant k) ↔
      (0 : V) ∈ e 1 ∧ (k : V) ∈ e 1 ∧ e 0 = ⟨(k : V),(0 : V)⟩ₖ := by
  simp [boundedNegConstant,eval_boundedNumeralGraph_iff,eval_boundedNegTagged]

private theorem eval_boundedNegBinary (k : ℕ) (e : Fin 6 → V) :
    V ⊧/e (boundedNegBinary k) ↔
      kpair.π₁ (e 1) ∈ e 4 ∧ kpair.π₂ (e 1) ∈ e 4 ∧
        (e 2) ‘ (kpair.π₁ (e 1)) ∈ e 5 ∧ (e 2) ‘ (kpair.π₂ (e 1)) ∈ e 5 ∧
        ⟨(e 2) ‘ (kpair.π₁ (e 1)),(e 2) ‘ (kpair.π₂ (e 1))⟩ₖ ∈ e 3 ∧
        (k : V) ∈ e 3 ∧ e 0 = ⟨(k : V),⟨(e 2) ‘ (kpair.π₁ (e 1)),
          (e 2) ‘ (kpair.π₂ (e 1))⟩ₖ⟩ₖ := by
  simp [boundedNegBinary,eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
    eval_boundedValueGraph_iff,eval_boundedKPairGraph_iff,eval_boundedNegTagged]

private theorem eval_boundedNegUnary (k : ℕ) (e : Fin 6 → V) :
    V ⊧/e (boundedNegUnary k) ↔ e 1 ∈ e 4 ∧ (e 2) ‘ (e 1) ∈ e 5 ∧
      (k : V) ∈ e 3 ∧ e 0 = ⟨(k : V),(e 2) ‘ (e 1)⟩ₖ := by
  change (e 1 ∈ e 4 ∧ ∃ u ∈ e 5,
    Semiformula.Evalm V (u :> e) Empty.elim
      (boundedValueGraph #0 #3 #2 ⋏ (boundedNegTagged k).subst ![#1,#0,#4])) ↔ _
  simp [eval_boundedValueGraph_iff,eval_boundedNegTagged]

@[simp] theorem eval_boundedInternalSetNegSupport_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetNegSupport ↔ (7 : V) ∈ e 0 ∧
      ∀ x ∈ e 0, kpair.π₁ x ∈ e 0 ∧ kpair.π₂ x ∈ e 0 := by
  simp [boundedInternalSetNegSupport,eval_boundedNumeralGraph_iff,
    eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff]

private theorem pair_components_mem {U a b : V} (hU : IsTransitive U)
    (hab : ⟨a,b⟩ₖ ∈ U) : a ∈ U ∧ b ∈ U := by
  have ht : ({a,b} : V) ∈ U := hU.transitive _ hab _ (by simp [kpair])
  exact ⟨hU.transitive _ ht a (by simp),hU.transitive _ ht b (by simp)⟩

/-- On arbitrary raw nodes, acceptance is exactly the unchanged total
step together with closure of its actual recursive reads. The support
and history are not assumed HF; that guard belongs to the later checker. -/
theorem eval_boundedInternalSetNegStep_iff (U A B f p y : V)
    (hU : IsTransitive U) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hSupport : V ⊧/![U] boundedInternalSetNegSupport)
    (hf : f ∈ B ^ A) (hp : p ∈ A) (hy : y ∈ B) :
    V ⊧/![y,p,f,U,A,B] boundedInternalSetNegStep ↔
      y = internalSetNegStep p f ∧ ∀ q, internalSetNegChild q p → q ∈ A := by
  classical
  obtain ⟨hSeven,hProj⟩ := (eval_boundedInternalSetNegSupport_iff _).mp hSupport
  have hP1 : kpair.π₁ p ∈ U := (hProj p (hAU p hp)).1
  have hP2 : kpair.π₂ p ∈ U := (hProj p (hAU p hp)).2
  have hyU := hBU y hy
  have hTag (k : Fin 8) : ((k : ℕ) : V) ∈ U := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk | hk
    · exact hU.transitive (7 : V) hSeven _
        ((SetSyntaxQuotation.natCode_mem_iff (V := V) k 7).mpr hk)
    · simpa only [hk] using hSeven
  have h0U : (0 : V) ∈ U := hTag 0
  have h1U : (1 : V) ∈ U := hTag 1
  have h2U : (2 : V) ∈ U := hTag 2
  have h3U : (3 : V) ∈ U := hTag 3
  have h4U : (4 : V) ∈ U := hTag 4
  have h5U : (5 : V) ∈ U := hTag 5
  have h6U : (6 : V) ∈ U := hTag 6
  have h7U : (7 : V) ∈ U := hTag 7
  have hValue (q : V) (hq : q ∈ A) : f ‘ q ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hq)
  have hBinary (k : ℕ) (hk : (k : V) ∈ U) (a : V) :
      V ⊧/![y,a,f,U,A,B] (boundedNegBinary k) ↔
        y = ⟨(k : V),⟨f ‘ (kpair.π₁ a),f ‘ (kpair.π₂ a)⟩ₖ⟩ₖ ∧
          kpair.π₁ a ∈ A ∧ kpair.π₂ a ∈ A := by
    rw [eval_boundedNegBinary]
    constructor
    · rintro ⟨hq,hr,_hu,_hv,_hPair,_hk,heq⟩
      exact ⟨heq,hq,hr⟩
    · rintro ⟨heq,hq,hr⟩
      exact ⟨hq,hr,hValue _ hq,hValue _ hr,(pair_components_mem hU (heq ▸ hyU)).2,hk,heq⟩
  have hUnary (k : ℕ) (hk : (k : V) ∈ U) (a : V) :
      V ⊧/![y,a,f,U,A,B] (boundedNegUnary k) ↔
        y = ⟨(k : V),f ‘ a⟩ₖ ∧ a ∈ A := by
    rw [eval_boundedNegUnary]
    constructor
    · rintro ⟨ha,_hu,_hk,heq⟩
      exact ⟨heq,ha⟩
    · rintro ⟨heq,ha⟩
      exact ⟨ha,hValue _ ha,hk,heq⟩
  have hB5 := hBinary 5 h5U (kpair.π₂ p)
  have hB4 := hBinary 4 h4U (kpair.π₂ p)
  have hU7 := hUnary 7 h7U (kpair.π₂ p)
  have hU6 := hUnary 6 h6U (kpair.π₂ p)
  have hEmpty (z : V) : (∀ x ∈ z, False) ↔ z = ∅ := isEmpty_iff_eq_empty
  have hShape : V ⊧/![y,p,f,U,A,B] boundedInternalSetNegStep ↔
      (kpair.π₁ p = (0 : V) ∧ y = ⟨(1 : V),kpair.π₂ p⟩ₖ) ∨
      (kpair.π₁ p = (1 : V) ∧ y = ⟨(0 : V),kpair.π₂ p⟩ₖ) ∨
      (kpair.π₁ p = (2 : V) ∧ y = internalSetFalsum) ∨
      (kpair.π₁ p = (3 : V) ∧ y = internalSetVerum) ∨
      (kpair.π₁ p = (4 : V) ∧ y = internalSetOr (f ‘ (kpair.π₁ (kpair.π₂ p)))
        (f ‘ (kpair.π₂ (kpair.π₂ p))) ∧ kpair.π₁ (kpair.π₂ p) ∈ A ∧ kpair.π₂ (kpair.π₂ p) ∈ A) ∨
      (kpair.π₁ p = (5 : V) ∧ y = internalSetAnd (f ‘ (kpair.π₁ (kpair.π₂ p)))
        (f ‘ (kpair.π₂ (kpair.π₂ p))) ∧ kpair.π₁ (kpair.π₂ p) ∈ A ∧ kpair.π₂ (kpair.π₂ p) ∈ A) ∨
      (kpair.π₁ p = (6 : V) ∧ y = internalSetExs (f ‘ (kpair.π₂ p)) ∧ kpair.π₂ p ∈ A) ∨
      (kpair.π₁ p = (7 : V) ∧ y = internalSetAll (f ‘ (kpair.π₂ p)) ∧ kpair.π₂ p ∈ A) ∨
      ((kpair.π₁ p ≠ (0 : V) ∧ kpair.π₁ p ≠ (1 : V) ∧ kpair.π₁ p ≠ (2 : V) ∧
        kpair.π₁ p ≠ (3 : V) ∧ kpair.π₁ p ≠ (4 : V) ∧ kpair.π₁ p ≠ (5 : V) ∧
        kpair.π₁ p ≠ (6 : V) ∧ kpair.π₁ p ≠ (7 : V)) ∧ y = ∅) := by
    simp [boundedInternalSetNegStep,eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
      eval_boundedNumeralGraph_iff,eval_boundedNegTagged,eval_boundedNegConstant,
      boundedNegNoTag,hP1,hP2,h0U,h1U,h2U,h3U,
      hB5,hB4,hU7,hU6,internalSetVerum,internalSetFalsum,internalSetAnd,internalSetOr,
      internalSetAll,internalSetExs,Matrix.constant_eq_singleton,hEmpty]
    rfl
  rw [hShape]
  clear hShape hBinary hUnary hB5 hB4 hU7 hU6
  unfold internalSetNegStep
  split_ifs <;>
    simp_all [internalSetNegChild,
      internalSetVerum,internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,
      and_assoc,and_comm]

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetNegSupport_stage {n : V} (hn : n ∈ (ω : V))
    (hSeed : (7 : V) ∈ cumulativeHierarchy n) :
    V ⊧/![cumulativeHierarchy n] boundedInternalSetNegSupport := by
  apply (eval_boundedInternalSetNegSupport_iff _).mpr
  refine ⟨hSeed,?_⟩
  intro x hx
  exact ⟨(IsOrdinal.nat hn).kpair_fst_mem_cumulativeHierarchy hx,
    (IsOrdinal.nat hn).kpair_snd_mem_cumulativeHierarchy hx⟩

end LO.FirstOrder.SetTheory
