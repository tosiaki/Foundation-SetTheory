module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionBodyCompilation
public import Foundation.FirstOrder.SetTheory.InternalSetHFCertifiedSupport
public import Foundation.FirstOrder.SetTheory.BoundedWitnessContainers

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A literal graph of a call record. Arguments are r,c,n,t,p,y,C:
the record, expression, context, argument map, continuation, result, and
a support for the intermediate pairs. -/
def boundedInternalGodelCallGraph : Semisentence ℒₛₑₜ 7 :=
  boundedWitnessBlock 3 #6
    (boundedKPairGraph #0 #6 #7 ⋏
      (boundedKPairGraph #1 #5 #0 ⋏
        (boundedKPairGraph #2 #1 #8 ⋏ boundedKPairGraph #3 #4 #2)))

theorem boundedInternalGodelCallGraph_membershipBounded :
    IsMembershipBounded boundedInternalGodelCallGraph :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (.and (boundedKPairGraph_membershipBounded _ _ _)
          (boundedKPairGraph_membershipBounded _ _ _))))

/-- Actual call membership, with H in place of the record coordinate. -/
def boundedInternalGodelCallIn : Semisentence ℒₛₑₜ 7 :=
  membershipBex #0 (boundedInternalGodelCallGraph.subst ![#0,#2,#3,#4,#5,#6,#7])

theorem boundedInternalGodelCallIn_membershipBounded :
    IsMembershipBounded boundedInternalGodelCallIn :=
  .bex _ (boundedInternalGodelCallGraph_membershipBounded.subst _)

/-- All rows of H must decode and pass the supplied local matrix.
Outer arguments X,H,C; the local matrix uses X,H,c,n,t,p,y,C. -/
def boundedInternalGodelHistoryRows (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #1 (boundedWitnessBlock 5 #3
    ((boundedInternalGodelCallGraph.subst ![#5,#0,#1,#2,#3,#4,#8]) ⋏
      φ.subst ![#6,#7,#0,#1,#2,#3,#4,#8]))

theorem boundedInternalGodelHistoryRows_membershipBounded {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalGodelHistoryRows φ) :=
  .ball _ (boundedWitnessBlock_membershipBounded _
    (.and (boundedInternalGodelCallGraph_membershipBounded.subst _) (hφ.subst _)))

/-- A whole-history matrix with a requested actual row and a separate
HF certificate for H. Arguments X,c,n,t,p,y,H,C,d,A,B,f. -/
def boundedInternalGodelHistoryCore (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 12 :=
  boundedHFDecodeWitness.subst ![#6,#8,#9,#10,#11] ⋏
    ((boundedInternalGodelHistoryRows φ).subst ![#0,#6,#7] ⋏
      boundedInternalGodelCallIn.subst ![#6,#1,#2,#3,#4,#5,#7])

theorem boundedInternalGodelHistoryCore_membershipBounded {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalGodelHistoryCore φ) :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and ((boundedInternalGodelHistoryRows_membershipBounded hφ).subst _)
      (boundedInternalGodelCallIn_membershipBounded.subst _))

/-- All six checking objects are in the single witness W. Arguments
X,c,n,t,p,y,W. The full reference table is not one of the objects. -/
def boundedInternalGodelHistoryWitness (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 7 :=
  boundedWitnessBlock 6 #6
    ((boundedInternalGodelHistoryCore φ).subst ![#6,#7,#8,#9,#10,#11,#0,#1,#2,#3,#4,#5])

theorem boundedInternalGodelHistoryWitness_membershipBounded {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalGodelHistoryWitness φ) :=
  boundedWitnessBlock_membershipBounded _ ((boundedInternalGodelHistoryCore_membershipBounded hφ).subst _)

def internalGodelHistoryVerifier (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 6 :=
  ∃⁰ (boundedInternalGodelHistoryWitness φ).subst ![#1,#2,#3,#4,#5,#6,#0]

theorem internalGodelHistoryVerifier_sigmaOne {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) : IsLevyFormula 𝚺 1 (internalGodelHistoryVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷 ((boundedInternalGodelHistoryWitness_membershipBounded hφ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem call_val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem call_val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

/-- The support guard contains only the three intermediate pairs. -/
theorem eval_boundedInternalGodelCallGraph_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelCallGraph ↔
      ⟨e 3,e 4⟩ₖ ∈ e 6 ∧
      ⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ ∈ e 6 ∧
      ⟨⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ,e 5⟩ₖ ∈ e 6 ∧
      e 0 = ⟨e 1,⟨⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ,e 5⟩ₖ⟩ₖ := by
  unfold boundedInternalGodelCallGraph
  rw [eval_boundedWitnessBlock]
  constructor
  · rintro ⟨w,hw,h⟩
    have hEq : w 0 = ⟨e 3,e 4⟩ₖ ∧ w 1 = ⟨e 2,w 0⟩ₖ ∧
        w 2 = ⟨w 1,e 5⟩ₖ ∧ e 0 = ⟨e 1,w 2⟩ₖ := by
      simpa only [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
        eval_boundedKPairGraph_iff,Semiterm.val_bvar] using h
    obtain ⟨h0,h1,h2,hr⟩ := hEq
    exact ⟨by simpa only [Semiterm.val_bvar,h0] using hw 0,
      by simpa only [Semiterm.val_bvar,h1,h0] using hw 1,
      by simpa only [Semiterm.val_bvar,h2,h1,h0] using hw 2,
      by simpa only [h2,h1,h0] using hr⟩
  · rintro ⟨ha,hb,hc,hr⟩
    refine ⟨![⟨e 3,e 4⟩ₖ,⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ,⟨⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ,e 5⟩ₖ],
      Fin.cases ha (Fin.cases hb (Fin.cases hc (fun i ↦ Fin.elim0 i))),?_⟩
    simp only [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      eval_boundedKPairGraph_iff,Semiterm.val_bvar]
    exact ⟨rfl,rfl,rfl,hr⟩

theorem eval_boundedInternalGodelCallIn_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelCallIn ↔
      ⟨e 3,e 4⟩ₖ ∈ e 6 ∧
      ⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ ∈ e 6 ∧
      ⟨⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ,e 5⟩ₖ ∈ e 6 ∧
      ⟨e 1,⟨⟨e 2,⟨e 3,e 4⟩ₖ⟩ₖ,e 5⟩ₖ⟩ₖ ∈ e 0 := by
  simp only [boundedInternalGodelCallIn,eval_membershipBex,Semiformula.eval_substs,
    call_val_terms_cons,call_val_terms_empty,Semiterm.val_bvar,Matrix.cons_val,
    eval_boundedInternalGodelCallGraph_iff]
  constructor
  · rintro ⟨r,hr,ha,hb,hc,rfl⟩
    exact ⟨ha,hb,hc,hr⟩
  · rintro ⟨ha,hb,hc,hr⟩
    exact ⟨_,hr,ha,hb,hc,rfl⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalGodelHistoryRows_iff (φ : Semisentence ℒₛₑₜ 8) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalGodelHistoryRows φ) ↔
      ∀ r ∈ e 1, ∃ c ∈ e 2, ∃ n ∈ e 2, ∃ t ∈ e 2, ∃ p ∈ e 2, ∃ y ∈ e 2,
        (V ⊧/![r,c,n,t,p,y,e 2] boundedInternalGodelCallGraph) ∧
        (V ⊧/![e 0,e 1,c,n,t,p,y,e 2] φ) := by
  simp only [boundedInternalGodelHistoryRows,eval_membershipBall,Semiterm.val_bvar]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  rw [eval_boundedWitnessBlock]
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨w 0,hw 0,w 1,hw 1,w 2,hw 2,w 3,hw 3,w 4,hw 4,?_⟩
    simpa only [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      Semiformula.eval_substs,call_val_terms_cons,call_val_terms_empty,Semiterm.val_bvar] using h
  · rintro ⟨c,hc,n,hn,t,ht,p,hp,y,hy,h⟩
    refine ⟨![c,n,t,p,y],Fin.cases hc (Fin.cases hn (Fin.cases ht (Fin.cases hp
      (Fin.cases hy (fun i ↦ Fin.elim0 i))))),?_⟩
    simpa only [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      Semiformula.eval_substs,call_val_terms_cons,call_val_terms_empty,Semiterm.val_bvar] using h

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalGodelHistoryCore_iff (φ : Semisentence ℒₛₑₜ 8) (e : Fin 12 → V) :
    V ⊧/e (boundedInternalGodelHistoryCore φ) ↔
      (V ⊧/![e 6,e 8,e 9,e 10,e 11] boundedHFDecodeWitness) ∧
      (V ⊧/![e 0,e 6,e 7] (boundedInternalGodelHistoryRows φ)) ∧
      (V ⊧/![e 6,e 1,e 2,e 3,e 4,e 5,e 7] boundedInternalGodelCallIn) := by
  simp only [boundedInternalGodelHistoryCore,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,Semiformula.eval_substs,call_val_terms_cons,
    call_val_terms_empty,Semiterm.val_bvar]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalGodelHistoryWitness_iff (φ : Semisentence ℒₛₑₜ 8) (e : Fin 7 → V) :
    V ⊧/e (boundedInternalGodelHistoryWitness φ) ↔
      ∃ w : Fin 6 → V, (∀ i, w i ∈ e 6) ∧
      V ⊧/![e 0,e 1,e 2,e 3,e 4,e 5,w 0,w 1,w 2,w 3,w 4,w 5]
        (boundedInternalGodelHistoryCore φ) := by
  simp only [boundedInternalGodelHistoryWitness,eval_boundedWitnessBlock,Semiterm.val_bvar]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  simp only [Semiformula.eval_substs,call_val_terms_cons,call_val_terms_empty,Semiterm.val_bvar]
  rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
/-- Unrestricted quantification occurs only at the single outer witness.
The rest of the verifier transfers over transitive sets. -/
theorem evalInSet_internalGodelHistoryVerifier_iff
    {φ : Semisentence ℒₛₑₜ 8} (hφ : IsMembershipBounded φ)
    {M : V} (hM : IsTransitive M) (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalGodelHistoryVerifier φ) ↔
      ∃ W ∈ M, V ⊧/![e 0,e 1,e 2,e 3,e 4,e 5,W] (boundedInternalGodelHistoryWitness φ) := by
  simp only [internalGodelHistoryVerifier,evalInSet_exs_iff]
  apply exists_congr
  intro W
  apply and_congr_right
  intro hW
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalGodelHistoryWitness_membershipBounded hφ).subst
    (![#1,#2,#3,#4,#5,#6,#0] : Fin 7 → Semiterm ℒₛₑₜ Empty 7)
  rw [hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)]
  simp only [Semiformula.eval_substs,call_val_terms_cons,call_val_terms_empty,
    Semiterm.val_bvar,Matrix.cons_val]

variable [V ⊧ₘ* 𝗭𝗙]

/-- An accepted history supplies actual HF rows, regardless of whether
the outside witness or the local support were assumed HF. -/
theorem boundedInternalGodelHistoryWitness_unpack (φ : Semisentence ℒₛₑₜ 8)
    {X c n t p y W : V}
    (h : V ⊧/![X,c,n,t,p,y,W] (boundedInternalGodelHistoryWitness φ)) :
    ∃ H ∈ cumulativeHierarchy (ω : V), ∃ C,
      (⟨c,⟨internalGodelBodyCompileState n t p,y⟩ₖ⟩ₖ : V) ∈ H ∧
      ∀ r ∈ H, ∃ a m u q z, r = (⟨a,⟨internalGodelBodyCompileState m u q,z⟩ₖ⟩ₖ : V) ∧
        V ⊧/![X,H,a,m,u,q,z,C] φ := by
  obtain ⟨w,_hw,hCore⟩ := (eval_boundedInternalGodelHistoryWitness_iff φ _).mp h
  obtain ⟨hDecode,hRows,hRoot⟩ := (eval_boundedInternalGodelHistoryCore_iff φ _).mp hCore
  refine ⟨w 0,boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hDecode,w 1,?_,?_⟩
  · exact ((eval_boundedInternalGodelCallIn_iff _).mp hRoot).2.2.2
  · intro r hr
    obtain ⟨a,_ha,m,_hm,u,_hu,q,_hq,z,_hz,hRecord,hLocal⟩ :=
      (eval_boundedInternalGodelHistoryRows_iff φ _).mp hRows r hr
    exact ⟨a,m,u,q,z,((eval_boundedInternalGodelCallGraph_iff _).mp hRecord).2.2.2,hLocal⟩

/-- It suffices to pack a literal local check of each row and a root
lookup with their shared HF support; no functionhood is required of H. -/
theorem exists_hf_boundedInternalGodelHistoryWitness (φ : Semisentence ℒₛₑₜ 8)
    {X c n t p y H C : V}
    (hH : H ∈ cumulativeHierarchy (ω : V)) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hRows : V ⊧/![X,H,C] (boundedInternalGodelHistoryRows φ))
    (hRoot : V ⊧/![H,c,n,t,p,y,C] boundedInternalGodelCallIn) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,c,n,t,p,y,W] (boundedInternalGodelHistoryWitness φ) := by
  obtain ⟨d,hd,A,hA,B,hB,f,hf,hDecode⟩ := exists_hf_boundedHFMembershipWitness hH
  let w : Fin 6 → V := ![H,C,d,A,B,f]
  let W := quoteInternalFiniteSet w Finset.univ
  have hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V) :=
    Fin.cases hH (Fin.cases hC (Fin.cases hd (Fin.cases hA (Fin.cases hB
      (Fin.cases hf (fun i ↦ Fin.elim0 i))))))
  refine ⟨W,(quoteInternalFiniteSet_isFinite w Finset.univ).mem_cumulativeHierarchy_omega ?_,?_⟩
  · intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hw i
  · apply (eval_boundedInternalGodelHistoryWitness_iff φ _).mpr
    refine ⟨w,fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩,?_⟩
    exact (eval_boundedInternalGodelHistoryCore_iff φ _).mpr ⟨hDecode,hRows,hRoot⟩

end LO.FirstOrder.SetTheory
