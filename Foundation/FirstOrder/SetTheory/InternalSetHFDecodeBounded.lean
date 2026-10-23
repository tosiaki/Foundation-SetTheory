module

public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.InternalSetPairRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Recognize a pair with both components in a supplied support. This
is a literal bounded formula, with no unbounded pair graph call. -/
def boundedPairInGraph (c A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift A)
    (boundedKPairGraph (Rew.bShift (Rew.bShift c)) #1 #0))

theorem boundedPairInGraph_membershipBounded (c A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPairInGraph c A) :=
  .bex A (.bex _ (boundedKPairGraph_membershipBounded _ _ _))

/-- The decoder's one-step graph, with every intermediate witness
bounded explicitly by the input support or the value bound. -/
def boundedHFDecodeStepGraph (y c f A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift A)
    (membershipBex (Rew.bShift (Rew.bShift B)) (membershipBex (Rew.bShift (Rew.bShift (Rew.bShift B)))
      (boundedKPairGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift c)))) #3 #2 ⋏
        (boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift f)))) #3 #1 ⋏
          (boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift f)))) #2 #0 ⋏
            boundedInsertGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift y)))) #1 #0)))))) ⋎
  (∼boundedPairInGraph c A ⋏ membershipBall y ⊥)

theorem boundedHFDecodeStepGraph_membershipBounded
    (y c f A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedHFDecodeStepGraph y c f A B) :=
  .or (.bex A (.bex _ (.bex _ (.bex _
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (boundedInsertGraph_membershipBounded _ _ _))))))))
    (.and (boundedPairInGraph_membershipBounded c A).neg (.ball y .falsum))

/-- Parameters are support A, value bound B, and computation graph f.
There are no rank, hierarchy, power-set or unbounded graph-call formulas
inside this verifier. It checks the recurrence only at actual graph rows. -/
def boundedHFDecodeCertificate : Semisentence ℒₛₑₜ 3 :=
  IsTransitive.dfn.subst ![#0] ⋏
    (boundedFunctionGraph #2 #0 #1 ⋏
      membershipBall #0 (membershipBall #2
        (boundedPairMemGraph #4 #1 #0 ➝ boundedHFDecodeStepGraph #0 #1 #4 #2 #3)))

theorem boundedHFDecodeCertificate_membershipBounded :
    IsMembershipBounded boundedHFDecodeCertificate :=
  .and (isTransitive_membershipBounded.subst ![#0])
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.ball #0 (.ball #2 ((boundedPairMemGraph_membershipBounded _ _ _).imp
        (boundedHFDecodeStepGraph_membershipBounded _ _ _ _ _)))))

/-- Output-first application witness: y, c, support A, bound B, graph f.
Only the three supplied certificate sets will be existentially quantified
in the finite-witness theorem; the checking formula itself is bounded. -/
def boundedHFDecodeWitness : Semisentence ℒₛₑₜ 5 :=
  Semiformula.rel Language.Set.Rel.mem ![#1,#2] ⋏
    (boundedHFDecodeCertificate.subst ![#2,#3,#4] ⋏ boundedPairMemGraph #4 #1 #0)

theorem boundedHFDecodeWitness_membershipBounded :
    IsMembershipBounded boundedHFDecodeWitness :=
  .and (.rel _ _) (.and (boundedHFDecodeCertificate_membershipBounded.subst ![#2,#3,#4])
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- An existential certificate presentation of the actual decoder.
The matrix is membership-bounded, but the three leading existential
quantifiers are not; this formula itself is not declared bounded. -/
def internalSetHFDecodeCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ boundedHFDecodeWitness.subst ![#3,#4,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedPairInGraph_iff (c A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedPairInGraph c A) ↔
      ∃ a ∈ A.valm V e ε, ∃ b ∈ A.valm V e ε, c.valm V e ε = ⟨a,b⟩ₖ := by
  simp [boundedPairInGraph, eval_boundedKPairGraph_iff]

theorem eval_boundedHFDecodeStepGraph_iff_rows (y c f A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedHFDecodeStepGraph y c f A B) ↔
      (∃ a ∈ A.valm V e ε, ∃ b ∈ A.valm V e ε,
        ∃ u ∈ B.valm V e ε, ∃ v ∈ B.valm V e ε,
          c.valm V e ε = ⟨a,b⟩ₖ ∧ ⟨a,u⟩ₖ ∈ f.valm V e ε ∧
            ⟨b,v⟩ₖ ∈ f.valm V e ε ∧ y.valm V e ε = insert u v) ∨
      ((¬ ∃ a ∈ A.valm V e ε, ∃ b ∈ A.valm V e ε, c.valm V e ε = ⟨a,b⟩ₖ) ∧
        IsEmpty (y.valm V e ε)) := by
  simp [boundedHFDecodeStepGraph, eval_boundedPairInGraph_iff,
    eval_boundedKPairGraph_iff, eval_boundedInsertGraph_iff, IsEmpty]

private theorem pair_components_mem_of_transitive {A a b : V} (hA : IsTransitive A)
    (hab : ⟨a,b⟩ₖ ∈ A) : a ∈ A ∧ b ∈ A := by
  have hDoubleton : doubleton a b ∈ A := hA.transitive _ hab _ (by simp [kpair, ← pair_eq_doubleton])
  exact ⟨hA.transitive _ hDoubleton a (by simp), hA.transitive _ hDoubleton b (by simp)⟩

theorem eval_boundedHFDecodeStepGraph_iff
    (y c f A B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V)
    (hA : IsTransitive (A.valm V e ε))
    (hf : f.valm V e ε ∈ B.valm V e ε ^ A.valm V e ε)
    (hc : c.valm V e ε ∈ A.valm V e ε) :
    Semiformula.Evalm V e ε (boundedHFDecodeStepGraph y c f A B) ↔
      y.valm V e ε = internalSetHFDecodeStep (c.valm V e ε) (f.valm V e ε) := by
  classical
  rw [eval_boundedHFDecodeStepGraph_iff_rows]
  constructor
  · rintro (⟨a,ha,b,hb,u,_hu,v,_hv,hPair,hau,hbv,hy⟩ | ⟨hNot,hy⟩)
    · rw [hPair,internalSetHFDecodeStep]
      simp only [isKPair_kpair, if_true, kpair.π₁_kpair, kpair.π₂_kpair]
      simpa only [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem hf hbv] using hy
    · have hNotPair : ¬ IsKPair (c.valm V e ε) := by
        rintro ⟨a,b,hPair⟩
        have hParts := pair_components_mem_of_transitive hA (hPair ▸ hc)
        exact hNot ⟨a,hParts.1,b,hParts.2,hPair⟩
      simpa only [internalSetHFDecodeStep, hNotPair, if_false, ← isEmpty_iff_eq_empty] using hy
  · intro hy
    by_cases hPair : IsKPair (c.valm V e ε)
    · obtain ⟨a,b,hPair⟩ := hPair
      have hParts := pair_components_mem_of_transitive hA (hPair ▸ hc)
      obtain ⟨u,hu,hau⟩ := exists_of_mem_function hf a hParts.1
      obtain ⟨v,hv,hbv⟩ := exists_of_mem_function hf b hParts.2
      refine Or.inl ⟨a,hParts.1,b,hParts.2,u,hu,v,hv,hPair,hau,hbv,?_⟩
      simpa only [hPair,internalSetHFDecodeStep,isKPair_kpair,if_true,kpair.π₁_kpair,
        kpair.π₂_kpair,value_eq_of_kpair_mem hf hau,value_eq_of_kpair_mem hf hbv] using hy
    · refine Or.inr ⟨?_,?_⟩
      · rintro ⟨a,_ha,b,_hb,hPairEq⟩
        exact hPair ⟨a,b,hPairEq⟩
      · simpa only [internalSetHFDecodeStep,hPair,if_false,← isEmpty_iff_eq_empty] using hy

/-- Exact semantics of the bounded checker. Its explicit support and
value bound force genuine functionhood, rather than treating malformed
graphs as totalized lookups. -/
@[simp] theorem eval_boundedHFDecodeCertificate_iff (e : Fin 3 → V) :
    V ⊧/e boundedHFDecodeCertificate ↔
      IsTransitive (e 0) ∧ e 2 ∈ e 1 ^ e 0 ∧
        IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep (e 2) := by
  have hRaw : V ⊧/e boundedHFDecodeCertificate ↔
      IsTransitive (e 0) ∧ e 2 ∈ e 1 ^ e 0 ∧
        ∀ p ∈ e 0, ∀ y ∈ e 1, ⟨p,y⟩ₖ ∈ e 2 →
          Semiformula.Evalm V (y :> p :> e) Empty.elim
            (boundedHFDecodeStepGraph #0 #1 #4 #2 #3) := by
    simp [boundedHFDecodeCertificate]
  rw [hRaw]
  constructor
  · rintro ⟨hA,hf,hRec⟩
    have hDom := domain_eq_of_mem_function hf
    refine ⟨hA,hf,IsFunction.of_mem hf,?_,?_⟩
    · intro p hp q hqp
      have hpA : p ∈ e 0 := hDom ▸ hp
      obtain ⟨a,b,hPair,hq⟩ := hqp
      have hParts := pair_components_mem_of_transitive hA (hPair ▸ hpA)
      rw [hDom]
      rcases hq with rfl | rfl
      · exact hParts.1
      · exact hParts.2
    · intro p hp
      have hpA : p ∈ e 0 := hDom ▸ hp
      obtain ⟨y,hy,hpy⟩ := exists_of_mem_function hf p hpA
      have hEq := (eval_boundedHFDecodeStepGraph_iff #0 #1 #4 #2 #3
        (y :> p :> e) Empty.elim hA hf hpA).mp (hRec p hpA y hy hpy)
      change y = internalSetHFDecodeStep p (e 2) at hEq
      exact hEq ▸ hpy
  · rintro ⟨hA,hf,hLocal⟩
    refine ⟨hA,hf,?_⟩
    intro p hp y _hy hpy
    apply (eval_boundedHFDecodeStepGraph_iff #0 #1 #4 #2 #3
      (y :> p :> e) Empty.elim hA hf hp).mpr
    have hpDom : p ∈ domain (e 2) := mem_domain_of_kpair_mem hpy
    exact (value_eq_of_kpair_mem hf hpy).symm.trans
      (value_eq_of_kpair_mem hf (hLocal.2.2 p hpDom))

@[simp] theorem eval_boundedHFDecodeWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedHFDecodeWitness ↔
      e 1 ∈ e 2 ∧
        (IsTransitive (e 2) ∧ e 4 ∈ e 3 ^ e 2 ∧
          IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep (e 4)) ∧
        ⟨e 1,e 0⟩ₖ ∈ e 4 := by
  simp [boundedHFDecodeWitness]
  simp [standardStructure]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Every accepted certificate computes the original decoder, even when
the witness sets are not HF. This is native rank-inductive soundness of
the local recurrence, not external induction over a finite trace. -/
theorem boundedHFDecodeWitness_sound {y c A B f : V}
    (h : V ⊧/![y,c,A,B,f] boundedHFDecodeWitness) : y = internalSetHFDecode c := by
  obtain ⟨_hc,⟨_hA,_hf,hLocal⟩,hPair⟩ := eval_boundedHFDecodeWitness_iff _ |>.mp h
  exact hLocal.pair_eq_rankRecursion internalSetPairChild.definable
    internalSetHFDecodeStep.definable (fun _ _ ↦ internalSetPairChild_rank_lt)
    internalSetHFDecodeStep_isPredecessorLocal hPair

/-- An HF input has HF support, bound and graph witnesses for the new
bounded verifier. The input may have nonstandard native finite rank. -/
theorem exists_hf_boundedHFDecodeWitness {c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetHFDecode c,c,A,B,f] boundedHFDecodeWitness := by
  obtain ⟨f,hfHF,hRank,hPair⟩ := exists_hf_internalSetHFDecode_certificate hc
  have hA : IsTransitive (domain f) := hRank.domain_isTransitive
  have hLocal := hRank.to_local (fun _ _ ↦ internalSetPairChild_rank_lt)
    internalSetHFDecodeStep_isPredecessorLocal
  refine ⟨domain f,IsOrdinal.ω.domain_mem_cumulativeHierarchy hfHF,
    range f,IsOrdinal.ω.range_mem_cumulativeHierarchy hfHF,f,hfHF,?_⟩
  apply (eval_boundedHFDecodeWitness_iff _).mpr
  exact ⟨mem_domain_of_kpair_mem hPair,⟨hA,isFunction_iff.mp hRank.1,hLocal⟩,hPair⟩

theorem internalSetHFDecode_eq_iff_hf_bounded_certificate {c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFDecode c ↔
      ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
        ∃ f ∈ cumulativeHierarchy (ω : V), V ⊧/![y,c,A,B,f] boundedHFDecodeWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedHFDecodeWitness hc
  · rintro ⟨A,_hA,B,_hB,f,_hf,h⟩
    exact boundedHFDecodeWitness_sound h

/-- Literal replacement for the existing fixed decoder graph at HF
inputs. The checking formula, unlike the old rank-based graph, now has
an actual syntactic membership-boundedness proof. No derivation is yet
produced by this evaluation theorem. -/
theorem eval_internalSetHFDecode_dfn_iff_hf_bounded_certificate {c y : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,c] internalSetHFDecode.dfn ↔
      ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
        ∃ f ∈ cumulativeHierarchy (ω : V), V ⊧/![y,c,A,B,f] boundedHFDecodeWitness := by
  simpa using internalSetHFDecode_eq_iff_hf_bounded_certificate hc y

/-- Every native input admits a checked certificate; these witnesses
need not be HF when the input is not HF. -/
theorem exists_boundedHFDecodeWitness (c : V) :
    ∃ A B f, V ⊧/![internalSetHFDecode c,c,A,B,f] boundedHFDecodeWitness := by
  let f := classFunctionRestriction (rankRecursion internalSetHFDecodeStep internalSetHFDecodeStep.definable)
    (rankRecursion.definable internalSetHFDecodeStep internalSetHFDecodeStep.definable)
    (cumulativeHierarchy (succ (rank c)))
  have hRank : IsRankRecursionGraph internalSetHFDecodeStep f :=
    rankRecursion_stage_isRankRecursionGraph internalSetHFDecodeStep internalSetHFDecodeStep.definable c
  have hPair : ⟨c,internalSetHFDecode c⟩ₖ ∈ f :=
    rankRecursion_stage_pair internalSetHFDecodeStep internalSetHFDecodeStep.definable c
  have hLocal := hRank.to_local (fun _ _ ↦ internalSetPairChild_rank_lt)
    internalSetHFDecodeStep_isPredecessorLocal
  refine ⟨domain f,range f,f,(eval_boundedHFDecodeWitness_iff _).mpr ?_⟩
  exact ⟨mem_domain_of_kpair_mem hPair,
    ⟨hRank.domain_isTransitive,isFunction_iff.mp hRank.1,hLocal⟩,hPair⟩

theorem internalSetHFDecode_eq_iff_bounded_certificate (c y : V) :
    y = internalSetHFDecode c ↔ ∃ A B f, V ⊧/![y,c,A,B,f] boundedHFDecodeWitness := by
  constructor
  · rintro rfl
    exact exists_boundedHFDecodeWitness c
  · rintro ⟨A,B,f,h⟩
    exact boundedHFDecodeWitness_sound h

theorem eval_internalSetHFDecode_dfn_iff_bounded_certificate {c y : V} :
    V ⊧/![y,c] internalSetHFDecode.dfn ↔ ∃ A B f, V ⊧/![y,c,A,B,f] boundedHFDecodeWitness := by
  simpa using internalSetHFDecode_eq_iff_bounded_certificate c y

@[simp] theorem eval_internalSetHFDecodeCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetHFDecodeCertificateGraph ↔ e 0 = internalSetHFDecode (e 1) := by
  have hEval : V ⊧/e internalSetHFDecodeCertificateGraph ↔
      ∃ A B f, V ⊧/![e 0,e 1,A,B,f] boundedHFDecodeWitness := by
    simp [internalSetHFDecodeCertificateGraph]
  rw [hEval]
  exact (internalSetHFDecode_eq_iff_bounded_certificate (e 1) (e 0)).symm

instance internalSetHFDecodeCertificateGraph.defined :
    ℒₛₑₜ-function₁[V] internalSetHFDecode via internalSetHFDecodeCertificateGraph :=
  ⟨eval_internalSetHFDecodeCertificateGraph_iff⟩

end LO.FirstOrder.SetTheory
